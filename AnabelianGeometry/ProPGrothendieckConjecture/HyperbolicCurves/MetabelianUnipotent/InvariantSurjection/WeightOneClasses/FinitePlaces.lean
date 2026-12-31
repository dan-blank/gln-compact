import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.InducedGroupMap
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Places.Main
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.KummerRigidity
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Genericity.LeastOrder
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.KummerRoots

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [T2Space P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  [TotallyDisconnectedSpace Q] {A : Cu X Q} {M : IntermediateField (Qb p) X.Ω}
theorem exists_continuous_hom_lift_conj (pro : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) {C} {k : ProPGrothendieck.Ge M →* P} (g : IsProPCurveGroup p C k) {τ : X.Au} (h : ∀ s ∈ X.PointwiseFixingSubgroup M, τ⁻¹ * s * τ ∈ A.J)
    (nc : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap M _) ∉ C → ∀ (s : X.Au) (u : ProPGrothendieck.Ge M), (∀ x, s x = u.1 x) → s • V = V → k u = 1 → A.π (τ⁻¹ * s * τ) = 1) :
    ∃ ψ : P →* Q, Continuous ψ ∧ ∀ (s : X.Au) (u : ProPGrothendieck.Ge M), (∀ x, s x = u.1 x) → ψ (k u) = A.π (τ⁻¹ * s * τ) := by
  have := g.1.2.2.2.1
  obtain ⟨ι, hι, tι, -⟩ := exists_geometric_group_hom_aut M (AlgEquiv.refl : X.Ω ≃ₐ[Qb p] X.Ω)
  have mJ : ∀ u, ι u ∈ X.PointwiseFixingSubgroup M := fun u => mem_Fx_iff_forall_apply_eq.2 fun x m => (hι u x).trans (u.1.commutes ⟨x, m⟩)
  let k' : ProPGrothendieck.Ge M →* Q := MonoidHom.mk' (fun u => A.π (τ⁻¹ * ι u * τ)) fun a b => by
    rw [← A.mp.mul _ (h _ (mJ a)) _ (h _ (mJ b)), map_mul]; congr 1; group
  have c : Continuous k' := continuous_of_continuousAt_one k' (by
    rw [ContinuousAt, map_one]
    exact (tendsto_nhds_of_tendsto_nhdsWithin (co_tend A.mp ⊤)).comp (Tendsto.comp (g := fun s => τ⁻¹ * s * τ) (y := automorphismGermFilter X) (fun _ o => f3_gm o τ) tι))
  obtain ⟨ψ, c1, c2⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker g k' c fun u hu => by
    by_contra n
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := k' u)) (Ne.symm n)
    obtain ⟨e, he⟩ := pro N.toOpenSubgroup
    refine hN (Subgroup.mem_sInf.1 hu (N.toSubgroup.comap k') ⟨N.isNormal'.comap k', N.isOpen.preimage c,
      by rw [Subgroup.index_comap]; exact exists_eq_pow_of_dvd_prime_pow Fact.out (he ▸ N.toSubgroup.relIndex_dvd_index_of_normal _), fun V v o s hs => ?_⟩) rfl
    have v' := Pl_Qb_iff_Pl_padic.1 v
    have ie : ι s • V = V := smul_valuationSubring_eq_iff₂.2 fun y => by rw [show ι s y = s.1 y from hι s y]; exact ((inertia_iff_decomposition v' _).1 hs y).symm
    have : k' s = 1 := nc V v' o _ s (hι s) ie (g.2.2.2.ge (Subgroup.mem_sInf.2 fun U w => w.2.2.2 V v o s hs))
    exact Subgroup.mem_comap.2 (this ▸ one_mem _)
  exact ⟨ψ, c1, fun s u a => by rw [c2, show s = ι u from AlgEquiv.ext fun x => (a x).trans (hι u x).symm]; rfl⟩
theorem finite_places_over_values_and_infinity (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) (jl : X.PointwiseFixingSubgroup M ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (jg : AutomorphismCondition X (· ∈ X.PointwiseFixingSubgroup M)) {B : Set (Qb p)} (f : B.Finite) :
    ∃ C : Set (ValuationSubring M), C.Finite ∧ ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap M _) ∉ C → V ∈ X.PP t Bᶜ := by
  obtain ⟨R, -, fR, hR⟩ := exists_finite_place_representatives hp ht jl jg f
  obtain ⟨R', -, fR', hR'⟩ := exists_finite_place_representatives (t := t⁻¹) hp (fun a => ht (IsAlgebraic.inv_iff.1 a)) (fun s m => mem_Fx_insert_Cs_iff.2
    ⟨by rw [map_inv₀, (mem_Fx_insert_Cs_iff.1 (jl m)).1], (mem_Fx_insert_Cs_iff.1 (jl m)).2⟩) jg (Set.finite_singleton 0)
  refine ⟨_, (fR.union fR').image fun V : X.ValuationRings => V.comap (algebraMap M _), fun V v n => ?_⟩
  have k : ∀ W ∈ R ∪ R', ∀ s ∈ X.PointwiseFixingSubgroup M, s • W ≠ V := fun W w s m e => n ⟨W, w, ValuationSubring.ext _ _ fun x => by
    rw [← e]
    change x.1 ∈ W ↔ x.1 ∈ s • W
    rw [← apply_mem_smul_valuationSubring_iff (s := s), mem_Fx_iff_forall_apply_eq.1 m _ x.2]⟩
  have tV : t ∈ V := by_contra fun o => by
    obtain ⟨W, w, s, m, e⟩ := hR' V ⟨v, inv_mem_and_ev_inv_eq_zero_of_notMem v o⟩
    exact k W (.inr w) s m e
  refine ⟨v, tV, fun o => ?_⟩
  obtain ⟨W, w, s, m, e⟩ := hR V ⟨v, tV, o⟩
  exact k W (.inl w) s m e
end ProPGrothendieck.HyperbolicCurves
