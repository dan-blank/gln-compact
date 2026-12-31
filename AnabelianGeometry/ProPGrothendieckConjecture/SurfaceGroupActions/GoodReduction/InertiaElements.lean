import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.ActionFromComponents

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Classical
theorem Ine.kp {L : Type} [Field L] {θ : L ≃+* L} {R : ValuationSubring L} (h : Ine θ R) (f : L) : θ f ∈ R ↔ f ∈ R := by
  refine ⟨fun a => by_contra fun b => ?_, fun a => ?_⟩
  · have f0 : f ≠ 0 := fun e => b (e ▸ R.zero_mem)
    have b1 : 1 < R.valuation f := not_le.1 (mt (R.valuation_le_one_iff f).1 b)
    have b2 : R.valuation f⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ b1
    have b3 := R.valuation.map_add_lt (h _ ((R.valuation_le_one_iff _).1 b2.le)) b2
    rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using f0))] at b3
    exact b3.not_ge ((R.valuation_le_one_iff _).2 a)
  · simpa using add_mem ((R.valuation_le_one_iff _).1 (h f a).le) a
theorem Ine.rs {L l : Type} [Field L] [Field l] {θ : L ≃+* L} {R : ValuationSubring L} {r : L → l} (hr : IsResidueMap₂ R r) (k : ∀ f, θ f ∈ R ↔ f ∈ R) : Ine θ R ↔ ∀ f ∈ R, r (θ f) = r f :=
  forall₂_congr fun f hf => (hr.eq_iff ((k f).2 hf) hf).symm
theorem sg_refl_of_ine_of_fx {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {B : Finset K} {σ : RingAut K} (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) (h : Ine σ O) (x : FixesCentresAndRadii T σ) :
    NodalCurveReduction.PreservesTreeAndInducesResidue O π T σ (RingEquiv.refl k) := ⟨h.kp, (Ine.rs hπ h.kp).1 h, x, fun j e => (hT.up j e).2⟩
end ProPGrothendieck.CurveFamilyReduction
