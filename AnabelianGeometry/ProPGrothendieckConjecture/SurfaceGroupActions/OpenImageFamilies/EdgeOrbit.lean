import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.Transport
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.ActionFromComponents
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.DirectionPoints
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Counting.FibrePoints
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.Norm

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
variable {K k : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field k] [CharZero k] [IsAlgClosed k]
  {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {B : Finset K} {M : CoordinatisedFunctionField K} (Φ : Fa O π M T.c T.ρ)
  (hN : FunctionAndNormValues₂) (hR : RegionValuesAndResidues) (hC : CharacterMultisetStatement) (hK : ReductionCountFormula) (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) (hE : CoordinatisedFunctionField.IsEtaleOutside M B)
include hC hK hπ hT hE
theorem finsum_ramificationIndex_specialising_eq (δ : Φ.GaussFamilyDirection) {x : Option K} (hx : In O π T (Φ.dw δ) x) : ∑ᶠ (P : M.FunctionFieldPlace) (_ : CoordinatisedFunctionField.xp P = x ∧ Φ.SpecializesToDirection P δ), CoordinatisedFunctionField.e P = CoordinatisedFunctionField.e δ.2 := by
  rw [((hC K k O π hπ T B M Φ hT hE).2.2 δ).2 x hx]
  have : ∀ ε : Φ.GaussFamilyDirection, (Φ.en ε = Φ.en δ ∧ Φ.AreEdgeDirections ε δ) = (ε = δ) := fun ε =>
    propext ⟨fun h => (hK K k O π hπ T B M Φ hT hE).1 _ _ h.1 h.2, fun h => h ▸ ⟨rfl, ed_refl Φ _⟩⟩
  simp only [this]
  exact finsum_cond_eq_left
include hN hR in
theorem exists_place_ramificationIndex_eq (δ : Φ.GaussFamilyDirection) (h : ¬ IsAnnulusDirection π T (Φ.dw δ)) : ∃ P : M.FunctionFieldPlace, In O π T (Φ.dw δ) (CoordinatisedFunctionField.xp P) ∧ CoordinatisedFunctionField.e P = CoordinatisedFunctionField.e δ.2 := by
  obtain ⟨x, hx⟩ := ((hR K k O π hπ T B hT).2 (Φ.dw δ)).2.1 h
  obtain ⟨P, rfl, hP⟩ := exists_place_specialises_of_mem_region Φ hN hC hπ hT hE δ hx.2.1
  refine ⟨P, hx.2.1, ?_⟩
  rw [← finsum_ramificationIndex_specialising_eq Φ hC hK hπ hT hE δ hx.2.1]
  have : ∀ Q : M.FunctionFieldPlace, (CoordinatisedFunctionField.xp Q = CoordinatisedFunctionField.xp P ∧ Φ.SpecializesToDirection Q δ) = (Q = P) := fun Q =>
    propext ⟨fun h => ((hK K k O π hπ T B M Φ hT hE).2.1 δ P Q hx h.1 hP h.2).symm, fun h => by rw [h]; exact ⟨rfl, hP⟩⟩
  simp only [this]
  exact finsum_cond_eq_left.symm
include hN hR in
theorem ramificationIndex_eq_one_away_from_nodes (δ : Φ.GaussFamilyDirection) {ξ : k} (hξ : CoordinatisedFunctionField.xp δ.2 = some ξ) (h : ¬ IsAnnulusDirection π T (Φ.dw δ))
    (hB : ∀ b ∈ B, (b - T.c (Φ.i δ.1)) / T.ρ (Φ.i δ.1) ∈ O → π ((b - T.c (Φ.i δ.1)) / T.ρ (Φ.i δ.1)) ≠ ξ) : CoordinatisedFunctionField.e δ.2 = 1 := by
  obtain ⟨P, hP, e⟩ := exists_place_ramificationIndex_eq Φ hN hR hC hK hπ hT hE δ h
  rw [← e]
  unfold Fa.dw at hP
  rw [hξ] at hP
  have := hP.1
  cases e' : CoordinatisedFunctionField.xp P with
  | none => simp [e', cl] at this
  | some a =>
    obtain ⟨b, c⟩ := (xp_eq_some_iff_mem_and_ev_eq P a).1 e'
    refine hE P ⟨b, fun m => ?_⟩
    rw [c] at m
    simp only [e', cl] at this
    split_ifs at this with o
    exact hB a m o (Option.some.inj this)
end ProPGrothendieck.NodalCurveReduction
