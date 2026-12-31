import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement

noncomputable section

namespace PadicSections
namespace G

theorem pow_pow_mul_eq_self₃ {R : Type} [Monoid R] {c : R} {p d : ℕ} (h : c ^ (p ^ d) = c) (x : ℕ) :
    c ^ (p ^ (d * x)) = c := by
  induction x with
  | zero => simp
  | succ x ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem pow_pow_eq_pow_pow_mod₃ {R : Type} [Monoid R] {c : R} {p n : ℕ} (h : c ^ (p ^ n) = c) (j : ℕ) :
    c ^ (p ^ j) = c ^ (p ^ (j % n)) := by
  conv_lhs => rw [← Nat.div_add_mod j n, pow_add, pow_mul, pow_pow_mul_eq_self₃ h]

end G
end PadicSections

end
