import Mathlib

noncomputable section
namespace PadicSections
namespace G

theorem valuation_lt_one_iff_mem_and_mul_ne_one {E : Type} [Field E] (W : ValuationSubring E) (x : E) :
    W.valuation x < 1 ↔ x ∈ W ∧ ∀ y ∈ W, x * y ≠ 1 := by
  constructor
  · intro h
    refine ⟨(W.valuation_le_one_iff x).1 h.le, fun y hy hxy => ?_⟩
    have h1 := (W.valuation_le_one_iff y).2 hy
    have : W.valuation x * W.valuation y = 1 := by rw [← map_mul, hxy, map_one]
    have h2 : W.valuation x * W.valuation y < 1 :=
      lt_of_lt_of_le (mul_lt_one_of_lt_of_le h h1) le_rfl
    exact absurd this (ne_of_lt h2)
  · rintro ⟨hx, hne⟩
    have h1 := (W.valuation_le_one_iff x).2 hx
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · exfalso
      have hx0 : x ≠ 0 := by rintro rfl; simp at h
      have hi : x⁻¹ ∈ W := by
        rw [← W.valuation_le_one_iff, map_inv₀, h, inv_one]
      exact hne _ hi (mul_inv_cancel₀ hx0)

end G
end PadicSections
