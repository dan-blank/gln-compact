import Mathlib

noncomputable section
namespace ShimuraEffective.SizeClosure
open Finset
open scoped Nat

def pw (x : ℕ) : ℕ := (x + 2) ^ (x + 2)
theorem pow_le {a b x : ℕ} (ha : a ≤ x + 2) (hb : b ≤ x + 2) : a ^ b ≤ pw x :=
  (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) hb)
theorem pw_mono : Monotone pw := fun _ _ h => pow_le (by omega) (by omega)
theorem sq_le (x : ℕ) : (x + 2) * (x + 2) ≤ pw x := (sq _).symm.trans_le (pow_le le_rfl (by omega))
theorem mul_le {a b x : ℕ} (ha : a ≤ x) (hb : b ≤ x) : a * b ≤ pw x := (Nat.mul_le_mul (by omega) (by omega)).trans (sq_le x)
theorem self_le_pw (x : ℕ) : x ≤ pw x := by nlinarith [sq_le x]
theorem fac_le (x : ℕ) : x ! ≤ pw x := (Nat.factorial_le_pow x).trans (pow_le (by omega) (by omega))
theorem self_le_iterate_pw (k x : ℕ) : x ≤ pw^[k] x := Function.id_le_iterate_of_id_le self_le_pw k x
theorem iterate_pw_mono {k l : ℕ} (h : k ≤ l) (x : ℕ) : pw^[k] x ≤ pw^[l] x := Function.monotone_iterate_of_id_le self_le_pw h x
theorem pw_le_ackermann_three (x : ℕ) : pw x ≤ ack 3 (ack 3 x) := by
  have a : (x + 2) * (x + 2) + 2 ≤ 2 ^ (x + 3) := by
    induction x with
    | zero => norm_num
    | succ n h => rw [show n + 1 + 3 = n + 3 + 1 from rfl, pow_succ]; nlinarith
  have b : pw x ≤ 2 ^ ((x + 2) * (x + 2)) := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans (pow_mul _ _ _).ge
  have c := Nat.pow_le_pow_right two_pos a
  have d : 0 < 2 ^ ((x + 2) * (x + 2)) := by positivity
  rw [ack_three, ack_three, Nat.sub_add_cancel (by nlinarith)]
  rw [pow_add] at c; omega
theorem ack_succ_add_eq_iterate (m n k : ℕ) : ack (m + 1) (n + k) = (ack m)^[k] (ack (m + 1) n) := by
  induction k with
  | zero => rfl
  | succ k h => rw [← add_assoc, ack_succ_succ, h, Function.iterate_succ_apply']
theorem iterate_ack_le_ack_succ (m : ℕ) {k R : ℕ} (h : 2 * k ≤ R) : (ack (m + 1))^[k] R ≤ ack (m + 2) R := by
  have := ack_succ_add_eq_iterate (m + 1) (R - k) k
  rw [Nat.sub_add_cancel (by omega)] at this
  refine ((ack_mono_right _).iterate k (le_trans ?_ (ack_le_ack (m₁ := 2) (by omega) le_rfl))).trans this.ge
  rw [ack_two]; omega
theorem iterate_pw_le_iterate_ack_three (k R : ℕ) : pw^[k] R ≤ (ack 3)^[2 * k] R :=
  (pw_mono.iterate_le_of_le (g := (ack 3)^[2]) pw_le_ackermann_three k R).trans (congrFun (Function.iterate_mul _ 2 k) R).ge
theorem iterate_pw_le_ack_four {k R : ℕ} (h : 4 * k ≤ R) : pw^[k] R ≤ ack 4 R := (iterate_pw_le_iterate_ack_three k R).trans (iterate_ack_le_ack_succ 2 (by omega))

end ShimuraEffective.SizeClosure
