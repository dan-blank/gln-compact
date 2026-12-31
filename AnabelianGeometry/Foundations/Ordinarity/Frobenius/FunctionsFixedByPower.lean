import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.TraceStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem autPow_add_apply (s : ConstantPreservingAut₃ k F) (a b : ℕ) (x : F) :
    (ConstantPreservingAutPowers.pow s (a + b)).σ x = (ConstantPreservingAutPowers.pow s a).σ ((ConstantPreservingAutPowers.pow s b).σ x) := by
  induction a with
  | zero => simp [ConstantPreservingAutPowers.pow_zero_apply]
  | succ a ih => rw [Nat.succ_add, ConstantPreservingAutPowers.pow_succ_apply, ih, ConstantPreservingAutPowers.pow_succ_apply]

theorem autPow_mul_apply_eq_self (s : ConstantPreservingAut₃ k F) (a : ℕ) (x : F) (hx : (ConstantPreservingAutPowers.pow s a).σ x = x) (n : ℕ) :
    (ConstantPreservingAutPowers.pow s (a * n)).σ x = x := by
  induction n with
  | zero => simp [ConstantPreservingAutPowers.pow_zero_apply]
  | succ n ih => rw [Nat.mul_succ, autPow_add_apply, hx, ih]

theorem pow_pow_eq_self_of_pow_eq_self₁₁ {K : Type*} [CommMonoid K] (c : K) (a : ℕ) (hc : c ^ a = c) (s : ℕ) :
    c ^ (a ^ s) = c := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ, pow_mul, ih, hc]

end O
end PadicSections
