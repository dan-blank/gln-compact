import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.DigitExtraction

namespace PadicSections
namespace G
namespace DigitBoxExpansion

open Finset

theorem low_expand (q : ℕ) (hq : 1 ≤ q) : ∀ (M r : ℕ), r < q ^ M →
    r = ∑ x ∈ range M, (r / q ^ x % q) * q ^ x := by
  intro M
  induction M with
  | zero => intro r hr; simp at hr; simp [hr]
  | succ M ih =>
    intro r hr
    have h1 : r / q < q ^ M := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hr; exact hr
    rw [sum_range_succ']
    have h2 := ih (r / q) h1
    have h3 : ∑ x ∈ range M, r / q ^ (x + 1) % q * q ^ (x + 1) = q * ∑ x ∈ range M, (r / q) / q ^ x % q * q ^ x := by
      rw [mul_sum]; apply sum_congr rfl; intro x _
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [h3, ← h2]; simp
    have := Nat.mod_add_div r q
    linarith

end DigitBoxExpansion
end G
end PadicSections
