import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

def FiniteValuationsAbove : Prop :=
  ∀ (L M : Type) [Field L] [Field M] [Algebra L M], FiniteDimensional L M →
    ∀ v : ValuationSubring L, {w : ValuationSubring M | w.comap (algebraMap L M) = v}.Finite

theorem mem_of_pow_eq_self_of_two_le {M : Type} [Field M] (w : ValuationSubring M) (a : M) (N : ℕ)
    (hN : 2 ≤ N) (ha : a ^ N = a) : a ∈ w := by
  by_cases h0 : a = 0
  · rw [h0]; exact w.zero_mem
  have h1 : a ^ (N - 1) = 1 := by
    have : a * a ^ (N - 1) = a * 1 := by
      rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega), ha]
    exact mul_left_cancel₀ h0 this
  rw [← w.valuation_le_one_iff]
  by_contra h
  push Not at h
  have h2 : 1 < w.valuation a ^ (N - 1) := one_lt_pow₀ h (by omega)
  rw [← map_pow, h1, map_one] at h2
  exact lt_irrefl _ h2

end KummerReductionSourceData
end G
end PadicSections
