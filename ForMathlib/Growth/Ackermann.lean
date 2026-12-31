import ForMathlib.Growth.Scale
later_mathlib

namespace FastGrowingBounds

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

theorem tower_eq_iterate (k x : ℕ) : tower k x = (2 ^ ·)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tower, ih, Function.iterate_succ_apply']

@[gcongr]
theorem tower_mono {k l x y : ℕ} (hkl : k ≤ l) (hxy : x ≤ y) : tower k x ≤ tower l y := by
  rw [tower_eq_iterate, tower_eq_iterate]
  calc (2 ^ ·)^[k] x ≤ (2 ^ ·)^[k] y := (pow_right_mono₀ one_le_two).iterate k hxy
    _ ≤ (2 ^ ·)^[l] y :=
      Function.monotone_iterate_of_id_le (fun _ => Nat.lt_two_pow_self.le) hkl y

theorem two_pow_le_ack_three (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  rw [ack_three, pow_add]
  omega

theorem pow_self_le_ack_three (x : ℕ) : x ^ x ≤ ack 3 (ack 3 x) :=
  have square_le : x * x ≤ ack 3 x := by
    have h := x.sq_le_two_pow_succ; have := x.one_le_two_pow; rw [ack_three, pow_add]; rw [sq] at h; omega
  calc x ^ x ≤ 2 ^ (x * x) := x.pow_le_two_pow_mul x
    _ ≤ 2 ^ ack 3 x := Nat.pow_le_pow_right two_pos square_le
    _ ≤ ack 3 (ack 3 x) := two_pow_le_ack_three _

theorem pow_self_le_ack {m : ℕ} (hm : 4 ≤ m) (x : ℕ) : x ^ x ≤ ack m x := by
  refine le_trans ?_ (ack_mono_left x hm)
  rcases x with _ | x
  · exact ack_pos 4 0
  calc (x + 1) ^ (x + 1) ≤ ack 3 (ack 3 (x + 1)) := pow_self_le_ack_three _
    _ ≤ ack 3 (ack 4 x) := ack_mono_right 3 (ack_succ_right_le_ack_succ_left 3 x)
    _ = ack 4 (x + 1) := (ack_succ_succ 3 x).symm

end FastGrowingBounds

namespace GrowthScale

open FastGrowingBounds

def ofPowSelfLE (u : ℕ → ℕ) (two_le : ∀ s : ℕ, 2 ≤ u s)
    (step : ∀ s : ℕ, u s ^ u s ≤ u (s + 1)) : GrowthScale where
  dim := u
  size := u
  two_le_dim := two_le
  dim_le_size _ := le_rfl
  two_mul_dim_le s := by grw [two_le s, Nat.mul_le_pow (Nat.ne_of_gt (two_le s)), step]
  size_pow_dim_le := step

def ackermann (m : ℕ) (hm : 4 ≤ m) : GrowthScale :=
  ofPowSelfLE (ack (m + 1)) (one_lt_ack_succ_left m)
    fun s => (pow_self_le_ack hm _).trans_eq (ack_succ_succ m s).symm

@[simp] theorem ackermann_apply {m : ℕ} (hm : 4 ≤ m) (s : ℕ) : ackermann m hm s = ack (m + 1) s :=
  rfl

theorem ack_four_two_mul_succ (s : ℕ) : ack 4 (2 * (s + 1)) = ack 3 (ack 3 (ack 4 (2 * s))) := by
  rw [mul_add_one, ack_succ_succ, ack_succ_succ]

def towers : GrowthScale :=
  ofPowSelfLE (fun s => ack 4 (2 * s)) (fun _ => one_lt_ack_succ_left 3 _)
    fun s => (pow_self_le_ack_three _).trans_eq (ack_four_two_mul_succ s).symm

@[simp] theorem towers_apply (s : ℕ) : towers s = ack 4 (2 * s) := rfl

variable {σ : GrowthScale} {m n s a : ℕ}

theorem Absorbs.id_of_ack (hσ : σ.Absorbs (ack m)) : σ.Absorbs id :=
  hσ.mono fun x => (lt_ack_right m x).le

end GrowthScale
