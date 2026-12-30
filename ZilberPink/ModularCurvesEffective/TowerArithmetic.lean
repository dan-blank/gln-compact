import Mathlib
import ZilberPink.ModularCurvesEffective.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective

theorem tw_tw (a b x : ℕ) : exponentialTower a (exponentialTower b x) = exponentialTower (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [tw_succ, ih, show a + 1 + b = (a + b) + 1 by omega, tw_succ]

theorem tw_le_succ (k x : ℕ) : exponentialTower k x ≤ exponentialTower (k + 1) x := by
  rw [tw_succ]; exact Nat.lt_two_pow_self.le

theorem tw_mono_left {a b : ℕ} (h : a ≤ b) (x : ℕ) : exponentialTower a x ≤ exponentialTower b x :=
  monotone_nat_of_le_succ (f := fun k => exponentialTower k x) (fun k => tw_le_succ k x) h

theorem le_tw (k x : ℕ) : x ≤ exponentialTower k x := tw_mono_left (Nat.zero_le k) x

theorem tw_mono (k : ℕ) {x y : ℕ} (h : x ≤ y) : exponentialTower k x ≤ exponentialTower k y := by
  induction k with
  | zero => exact h
  | succ k ih => rw [tw_succ, tw_succ]; exact Nat.pow_le_pow_right (by norm_num) ih

theorem Big.mono {M M' : ℕ} (h : Big M) (h' : M ≤ M') : Big M' := le_trans h h'

theorem Big.tw {M : ℕ} (h : Big M) (k : ℕ) : Big (exponentialTower k M) := h.mono (le_tw k M)

theorem Big.pow_le {M : ℕ} (h : Big M) {c : ℕ} (hc : c ≤ 1000) : M ^ c ≤ 2 ^ M := by
  have h' : 65536 ≤ M := h
  obtain ⟨q, hq⟩ : ∃ q, q = M / 1000 := ⟨_, rfl⟩
  have hq65 : 65 ≤ q := by omega
  have key : ∀ q, 65 ≤ q → 1000 * (q + 1) ≤ 2 ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ q hq ih => rw [pow_succ]; omega
  have h1 : M ≤ 2 ^ q := le_trans (by omega) (key q hq65)
  calc M ^ c ≤ (2 ^ q) ^ c := Nat.pow_le_pow_left h1 c
    _ = 2 ^ (q * c) := by rw [← pow_mul]
    _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.div_mul_le_self M 1000])

theorem up {M k c a : ℕ} (h : Big M) (hc : c ≤ 1000) (ha : a ≤ exponentialTower k M ^ c) : a ≤ exponentialTower (k + 1) M :=
  le_trans ha (by rw [tw_succ]; exact (h.tw k).pow_le hc)

theorem up_pow {M k c a b : ℕ} (h : Big M) (hc : c ≤ 999) (ha : a ≤ exponentialTower (k + 1) M)
    (hb : b ≤ exponentialTower k M ^ c) : a ^ b ≤ exponentialTower (k + 2) M := by
  rw [tw_succ] at ha
  calc a ^ b ≤ (2 ^ exponentialTower k M) ^ b := Nat.pow_le_pow_left ha b
    _ = 2 ^ (exponentialTower k M * b) := by rw [← pow_mul]
    _ ≤ 2 ^ exponentialTower (k + 1) M := Nat.pow_le_pow_right (by norm_num)
        (up h (c := c + 1) (by omega) (by rw [pow_succ']; exact Nat.mul_le_mul_left _ hb))
    _ = exponentialTower (k + 2) M := (tw_succ _ _).symm

end ModularCurvesEffective
