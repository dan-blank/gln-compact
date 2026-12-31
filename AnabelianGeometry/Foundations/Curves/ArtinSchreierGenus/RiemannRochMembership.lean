import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
noncomputable section
open Classical
namespace PadicSections.G.UniformizerUnderAutomorphism
open PadicSections.B

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem lt_one_iff (W : HPlace k L) {x : L} (hx : x ≠ 0) : W.1.valuation x < 1 ↔ x⁻¹ ∉ W.1 := by
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < W.1.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  rw [one_lt_inv₀ h0]

theorem le_iff (W : HPlace k L) {a b : L} (hb : b ≠ 0) :
    W.1.valuation a ≤ W.1.valuation b ↔ a * b⁻¹ ∈ W.1 := by
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀, ← div_eq_mul_inv]
  have h0 : 0 < W.1.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
  rw [div_le_one₀ h0]

end PadicSections.G.UniformizerUnderAutomorphism
