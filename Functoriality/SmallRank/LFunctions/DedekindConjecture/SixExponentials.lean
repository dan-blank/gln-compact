import Mathlib
import Functoriality.SmallRank.LFunctions.ArtinConjecture.FormalEulerProduct
section
open Complex NumberField
namespace DedekindConjecture.SixExponentials₂

variable {K : Type} [Field K] [NumberField K]

def Good (d : K) (H : ℝ) (n : ℕ) (α : K) : Prop :=
  IsIntegral ℤ (d ^ n * α) ∧ house (d ^ n * α) ≤ H ^ n

theorem good_zero (d : K) (H : ℝ) : Good d H 0 1 := by
  have := house_intCast (K := K) 1
  simp only [Int.cast_one, abs_one] at this
  simp [Good, this, isIntegral_one]

theorem Good.mul {d : K} {H : ℝ} {n m : ℕ} {α β : K} (h : Good d H n α) (h' : Good d H m β) :
    Good d H (n + m) (α * β) := by
  have e : d ^ (n + m) * (α * β) = (d ^ n * α) * (d ^ m * β) := by ring
  rw [Good, e, pow_add]
  exact ⟨h.1.mul h'.1, (house_mul_le _ _).trans
    (mul_le_mul h.2 h'.2 (house_nonneg _) ((house_nonneg _).trans h.2))⟩

theorem Good.pow {d : K} {H : ℝ} {α : K} (h : Good d H 1 α) (k : ℕ) : Good d H k (α ^ k) := by
  induction k with
  | zero => simpa using good_zero d H
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem Good.mono {d : K} {H : ℝ} (h1 : Good d H 1 1) {n m : ℕ} {α : K} (h : Good d H n α)
    (hm : n ≤ m) : Good d H m α := by
  have := h.mul (h1.pow (m - n))
  rwa [Nat.add_sub_cancel' hm, one_pow, mul_one] at this

end DedekindConjecture.SixExponentials₂
end
section
open Complex
namespace DedekindConjecture
def PrimePow : Prop := ∀ s : ℂ, s.im ≠ 0 → ∀ P : Set ℕ, P.Infinite → (∀ p ∈ P, p.Prime) →
  ∃ p ∈ P, ¬ IsAlgebraic ℚ ((p : ℂ) ^ (-s))
end DedekindConjecture
end
