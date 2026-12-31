import Mathlib
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Constants

noncomputable section

namespace PadicSections
namespace G
namespace SplitPlaceFixedPolynomial

open Polynomial HE ConstantResidueUnique

variable (p : ℕ) [Fact p.Prime]

theorem lt_one_iff (W : ValuationSubring (RatFuncZModClosure p)) (x : RatFuncZModClosure p) :
    W.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ W := by
  by_cases h0 : x = 0
  · simp [h0]
  · simp only [h0, false_or]
    rw [← W.valuation_le_one_iff, map_inv₀, not_le]
    have h3 : W.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
    exact (one_lt_inv_iff₀.trans (and_iff_right (zero_lt_iff.mpr h3))).symm

end SplitPlaceFixedPolynomial
end G
end PadicSections
