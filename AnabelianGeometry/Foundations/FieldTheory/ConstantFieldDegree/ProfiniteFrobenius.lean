import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteIntegers.ProfinitePowers

noncomputable section

namespace PadicSections
namespace G
namespace ProfiniteFrobeniusOnConstants

variable {L : Type} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]

theorem pow_shift {x : L} {n : ℕ} (hx : x ^ (p ^ n) = x) (j : ℕ) :
    x ^ (p ^ (j + n)) = x ^ (p ^ j) := by
  rw [pow_add, pow_mul, ← pow_mul, mul_comm, pow_mul, hx]

theorem pow_shift_mul {x : L} {n : ℕ} (hx : x ^ (p ^ n) = x) (j m : ℕ) :
    x ^ (p ^ (j + n * m)) = x ^ (p ^ j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show j + n * (m + 1) = (j + n * m) + n by ring, pow_shift p hx, ih]

theorem pow_mul_fix {x : L} {n : ℕ} (hx : x ^ (p ^ n) = x) (m : ℕ) :
    x ^ (p ^ (n * m)) = x := by
  have := pow_shift_mul p hx 0 m
  simpa using this

def kF : Subfield L where
  carrier := {x | ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x}
  mul_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
    rw [mul_pow, pow_mul_fix p hx, mul_comm n m, pow_mul_fix p hy]
  one_mem' := ⟨1, le_rfl, one_pow _⟩
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
    rw [add_pow_char_pow, pow_mul_fix p hx, mul_comm n m, pow_mul_fix p hy]
  zero_mem' := ⟨1, le_rfl, by simp [(Fact.out : p.Prime).ne_zero]⟩
  neg_mem' := by
    rintro x ⟨n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    have := sub_pow_char_pow (0 : L) x (p := p) (n := n)
    simpa [zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero), hx] using this
  inv_mem' := by
    rintro x ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [inv_pow, hx]⟩

end ProfiniteFrobeniusOnConstants
end G
end PadicSections
