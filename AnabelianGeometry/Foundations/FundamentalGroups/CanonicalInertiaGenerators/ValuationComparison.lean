import Mathlib

namespace PadicSections
namespace G
namespace ValuationSubringComparison

theorem vle {F : Type} [Field F] (A : ValuationSubring F) (a b : F) :
    A.valuation a ≤ A.valuation b ↔ (b = 0 → a = 0) ∧ (b ≠ 0 → a / b ∈ A) := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, Valuation.zero_iff, ne_eq, not_true_eq_false,
      IsEmpty.forall_iff, and_true, forall_const]
  · have hv : A.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
    rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 hv)]
    simp [hb]

theorem tr {F F' : Type} [Field F] [Field F'] (A : ValuationSubring F') (f : F →+* F') (a b : F) :
    (A.comap f).valuation a ≤ (A.comap f).valuation b ↔ A.valuation (f a) ≤ A.valuation (f b) := by
  rw [vle, vle, ValuationSubring.mem_comap, map_div₀]
  simp only [ne_eq, map_eq_zero]

end ValuationSubringComparison
end G
end PadicSections
