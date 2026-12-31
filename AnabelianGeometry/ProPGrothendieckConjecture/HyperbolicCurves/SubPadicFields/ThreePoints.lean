import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.SubPadicGalois
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.NonconstantUnit
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.Main
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.ModelsAndCentres
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.CurveStructure

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (K : Type) [Field K] [Algebra K X.Ω] {t : X.Ω}
def threePointPlaces (t : X.Ω) : Set (ValuationSubring K⟮t⟯) := {W | (∀ c, algebraMap K K⟮t⟯ c ∈ W) ∧ ∃ x : K⟮t⟯, x.1 ∈ tripodCoordinates t ∧ x ∉ W}
variable {K} (hK : ∀ x : X.Ω, IsAlgebraic K x ↔ IsAlgebraic (Qb p) x)
theorem tripodCoordinates_subset_adjoin : ∀ x ∈ tripodCoordinates t, x ∈ K⟮t⟯ := by
  have m := mem_adjoin_simple_self K t
  rintro x (rfl | rfl | rfl)
  exacts [m, inv_mem m, inv_mem (sub_mem m (one_mem _))]
include hK
theorem pl_and_comap_notMem_iff_isPlaceOffPunctures {V : X.ValuationRings} : IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap K⟮t⟯ X.Ω) ∉ threePointPlaces K t ↔ isPlaceOffPunctures t V := by
  have e : IsPlaceTrivialOnConstants K V ↔ IsPlaceTrivialOnConstants (Qb p) V := by simp only [IsPlaceTrivialOnConstants, hK]
  exact ⟨fun ⟨v, h⟩ => ⟨e.1 v, fun x hx => by_contra fun n => h ⟨fun c => v.2 _ (isAlgebraic_algebraMap c), ⟨x, tripodCoordinates_subset_adjoin x hx⟩, hx, n⟩⟩,
    fun h => ⟨e.2 h.1, fun ⟨_, x, a, b⟩ => b (h.2 x a)⟩⟩
variable [Algebra.IsAlgebraic K⟮t⟯ X.Ω]
theorem exists_surjective_geometric_group_threePointPlaces : ∃ ψ : Ge K⟮t⟯ →* Ge (Qb p)⟮t⟯, Function.Surjective ψ ∧ (∀ u x, (ψ u).1 x = u.1 x) ∧
    ∀ P, p ∈ P → ∀ n ∈ NuS _ (threePointPlaces K t) P, ψ n ∈ MaxProPUnramifiedKernel _ (puncturePlaces _ t) p := by
  have f : ∀ {k k' : Type} [Field k] [Field k'] [Algebra k X.Ω] [Algebra k' X.Ω], (∀ x : X.Ω, IsAlgebraic k' x → IsAlgebraic k x) → ∀ u : Ge k⟮t⟯,
      ∃ v : Ge k'⟮t⟯, ∀ x, v.1 x = u.1 x := fun {k k'} _ _ _ _ h u =>
    ⟨⟨.ofRingEquiv (f := u.1.toRingEquiv) fun y => adjoin_induction k' (p := fun x _ => u.1 x = x) (by rintro _ rfl; exact u.1.commutes (AdjoinSimple.gen _ _))
      (fun c => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (h _ (isAlgebraic_algebraMap c))) (fun _ _ _ _ a b => by rw [map_add, a, b]) (fun _ _ a => by rw [map_inv₀, a])
      (fun _ _ _ _ a b => by rw [map_mul, a, b]) y.2, (mem_Ge_iff_fixes_algebraic _ _).2 fun x o => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 x (h x o)⟩, fun _ => rfl⟩
  choose F hF using f fun x => (hK x).2
  let ψ : Ge K⟮t⟯ →* Ge (Qb p)⟮t⟯ := .mk' F fun u v => Subtype.ext (AlgEquiv.ext fun x => by simp [hF])
  have c : Continuous ψ := (FinitelyGeneratedFields.continuous_monoidHom_galois_of_eventually_fixes ((Ge _).subtype.comp ψ) fun x =>
    ((continuous_subtype_val.tendsto' (1 : Ge K⟮t⟯) 1 rfl).eventually (FinitelyGeneratedFields.eventually_nhds_one_algEquiv_apply_eq (E := K⟮t⟯) x)).mono fun u e => (hF u x).trans e).subtype_mk fun u => (ψ u).2
  refine ⟨ψ, fun v => (f (fun x => (hK x).1) v).imp fun u e => Subtype.ext (AlgEquiv.ext fun x => (hF u x).trans (e x)), hF,
    fun P m n o => (mem_maxProPUnramifiedKernel_iff_forall_covering (mem_adjoin_simple_self _ _)).2 fun U ⟨a, b, ⟨k, d⟩, i⟩ => Subgroup.mem_sInf.1 o (U.comap ψ) ⟨a.comap _, b.preimage c, fun q u v => ?_,
      fun V v w s j => i V ((pl_and_comap_notMem_iff_isPlaceOffPunctures hK).1 ⟨v, w⟩) _ fun x o => (hF s x).symm ▸ j x o⟩⟩
  rw [Subgroup.index_comap] at v
  rwa [(Nat.prime_dvd_prime_iff_eq u Fact.out).1 (u.dvd_of_dvd_pow (d ▸ v.trans (U.relIndex_dvd_index_of_normal _)))]
end
end ProPGrothendieck.HyperbolicCurves
