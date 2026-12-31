import Mathlib
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

noncomputable section

namespace PadicSections
namespace G
namespace FiniteConstantPowers

theorem pow_iter {R : Type} [Monoid R] {p a : ℕ} {x : R} (h : x ^ (p ^ a) = x) (k : ℕ) :
    x ^ (p ^ (a * k)) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem common {R : Type} [Monoid R] {p : ℕ} {x y : R}
    (hx : ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) (hy : ∃ n : ℕ, 1 ≤ n ∧ y ^ (p ^ n) = y) :
    ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x ∧ y ^ (p ^ n) = y := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
    pow_iter hxa b, ?_⟩
  rw [mul_comm]; exact pow_iter hyb a

theorem unit_of {F : Type} [Field F] {q : ℕ} (hq : 2 ≤ q) {x : F} (hx : x ^ q = x) (h0 : x ≠ 0) :
    x ^ (q - 1) = 1 := by
  have : x * x ^ (q - 1) = x * 1 := by
    rw [mul_one, ← pow_succ']; rw [show q - 1 + 1 = q by omega]; exact hx
  exact mul_left_cancel₀ h0 this

end FiniteConstantPowers
end G
end PadicSections
