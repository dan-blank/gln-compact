import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PlaceValueInverse

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem one_lt_iff (V : ValuationSubring F) (y : F) : 1 < V.valuation y ↔ y ∉ V := by
  rw [← not_le, V.valuation_le_one_iff]

theorem lt_one_iff (V : ValuationSubring F) (y : F) : V.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ V := by
  by_cases h : y = 0
  · subst h; simp
  · rw [← one_lt_iff, map_inv₀]
    simp only [h, false_or]
    have : 0 < V.valuation y := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 h
    exact (one_lt_inv₀ this).symm


end PlaceValueInverse
end G
end PadicSections
