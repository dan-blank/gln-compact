import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantBaseChange
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups
import AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine

noncomputable section
namespace ProPGrothendieck.NodalFibres
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion

theorem finite_poles_of_nonconstant {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [CharZero K] [IsAlgClosed Ω] (h1 : Algebra.trdeg K Ω = 1) {L : IntermediateField K Ω}
    (f : L.FG) (x : L) (n : Transcendental K x.1) : {W : ValuationSubring L | (∀ c, algebraMap K L c ∈ W) ∧ x ∉ W}.Finite := by
  have n' : Transcendental K x.1⁻¹ := mt IsAlgebraic.inv_iff.1 n
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h1 _ (mem_adjoin_simple_self K _) n').2
  have u := existsUnique_place_at_natCast n' rfl (u := AdjoinSimple.gen K x.1⁻¹) rfl 0
  have le : K⟮x.1⁻¹⟯ ≤ L := adjoin_simple_le_iff.2 (inv_mem x.2)
  refine (klF le f (Set.Subsingleton.finite (s := Set.ofPred _) fun _ a _ b => u.unique a b)).subset fun W ⟨a, b⟩ => ⟨a, fun o => b ?_⟩
  have e : (inclusion le : _ →+* L) (AdjoinSimple.gen K x.1⁻¹ - (0 : ℕ))⁻¹ = x := Subtype.ext (by
    rw [Nat.cast_zero, sub_zero]; exact inv_inv x.1)
  rw [← e]
  exact o

theorem map_mem_nuS_of_base_change {K K' Ω : Type} [Field K] [Field K'] [Field Ω] [Algebra K Ω] [Algebra K' Ω] {L : IntermediateField K Ω} {L' : IntermediateField K' Ω}
    {C C'} (P : Set ℕ) (hC : ∀ V, IsPlaceTrivialOnConstants K' V → V.comap (algebraMap L' Ω) ∉ C' → IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap L Ω) ∉ C) (r : Ge L' →* Ge L) (hc : Continuous r)
    (hr : ∀ s x, (r s).1 x = s.1 x) {s} (hs : s ∈ NuS L' C' P) : r s ∈ NuS L C P := by
  refine Subgroup.mem_sInf.2 fun U ⟨h1, h2, h3, h4⟩ => ?_
  refine Subgroup.mem_sInf.1 hs (U.comap r) ⟨h1.comap r, h2.preimage hc, fun q a b => h3 q a (b.trans ?_), fun V hV n t ht =>
    h4 V (hC V hV n).1 (hC V hV n).2 (r t) fun x hx => by rw [hr]; exact ht x hx⟩
  rw [Subgroup.index_comap]
  exact Subgroup.relIndex_dvd_index_of_normal U _

section
variable {k k' Ω : Type} [Field k] [Field k'] [Field Ω] [Algebra k Ω] [Algebra k' Ω] [Algebra k k'] [IsScalarTower k k' Ω] [Algebra.IsAlgebraic k k']

theorem pl_base_change_iff (V : ValuationSubring Ω) : IsPlaceTrivialOnConstants k' V ↔ IsPlaceTrivialOnConstants k V :=
  and_congr_right' (forall_congr' fun x => imp_congr_left (isAlgebraic_iff_of_algebraic_base x))

omit [IsScalarTower k k' Ω] [Algebra.IsAlgebraic k k'] in
theorem places_over_finite_set_base_change [CharZero k] [IsAlgClosed Ω] (h1 : Algebra.trdeg k' Ω = 1) {M : IntermediateField k Ω} {M' : IntermediateField k' Ω} [Algebra.IsAlgebraic M Ω]
    (le : ∀ x ∈ M, x ∈ M') (f : M'.FG) {C : Set (ValuationSubring M)} (hC : C.Finite) :
    ∃ C' : Set (ValuationSubring M'), C'.Finite ∧ ∀ V, IsPlaceTrivialOnConstants k' V → (V.comap (algebraMap M' Ω) ∈ C' ↔ V.comap (algebraMap M Ω) ∈ C) := by
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  refine ⟨⋃ A ∈ C, (fun V : ValuationSubring Ω => V.comap (algebraMap M' Ω)) '' {V | IsPlaceTrivialOnConstants k' V ∧ V.comap (algebraMap M Ω) = A}, hC.biUnion fun A _ => ?_, fun V hV => ⟨fun o => ?_,
    fun o => Set.mem_biUnion o ⟨V, ⟨hV, rfl⟩, rfl⟩⟩⟩
  · rcases Set.eq_empty_or_nonempty {V | IsPlaceTrivialOnConstants k' V ∧ V.comap (algebraMap M Ω) = A} with e | ⟨V0, p0, rfl⟩
    · rw [e, Set.image_empty]; exact Set.finite_empty
    obtain ⟨x, hx⟩ : ∃ x, algebraMap M Ω x ∉ V0 := not_forall.1 fun o => p0.1 (valuationSubring_eq_top_of_isAlgebraic V0 o)
    refine (finite_poles_of_nonconstant h1 f ⟨x.1, le _ x.2⟩ fun a => hx (p0.2 _ a)).subset ?_
    rintro _ ⟨V, ⟨a, b⟩, rfl⟩
    exact ⟨fun c => a.2 _ (isAlgebraic_algebraMap c), fun o => hx ((SetLike.ext_iff.1 b x).1 o)⟩
  · obtain ⟨A, hA, V1, ⟨-, rfl⟩, e⟩ := Set.mem_iUnion₂.1 o
    rwa [show V.comap (algebraMap M Ω) = V1.comap (algebraMap M Ω) from
      ValuationSubring.ext _ _ fun x => (SetLike.ext_iff.1 e ⟨x.1, le _ x.2⟩).symm]

end

end ProPGrothendieck.NodalFibres
