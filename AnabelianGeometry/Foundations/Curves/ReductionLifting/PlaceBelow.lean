import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section
namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.V

theorem valuation_le_iff_div_mem₂ {F : Type} [Field F] (A : ValuationSubring F) (a b : F) (hb : b ≠ 0) :
    A.valuation a ≤ A.valuation b ↔ a / b ∈ A := by
  rw [← A.valuation_le_one_iff, map_div₀]
  have : A.valuation b ≠ 0 := by simpa using hb
  constructor
  · intro h; exact div_le_one_of_le₀ h zero_le
  · intro h
    have hb' : 0 < A.valuation b := zero_lt_iff.2 this
    exact (div_le_one₀ hb').1 h

theorem valuation_lt_one_iff_inv_notMem₄ {F : Type} [Field F] (A : ValuationSubring F) (a : F) (ha : a ≠ 0) :
    A.valuation a < 1 ↔ a⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, map_inv₀, not_le]
  have : A.valuation a ≠ 0 := by simpa using ha
  rw [one_lt_inv₀ (zero_lt_iff.2 this)]

end G
end PadicSections
