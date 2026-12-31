import Mathlib

namespace Maass.Invariance
open Filter Topology Finset
open scoped Nat

variable {R : Type*} [CommRing R] [Algebra ℝ R] {α : Type*} {ω : α → R}

theorem hasDerivAt_pow (L : R →ₗ[ℝ] ℝ) (x y : R) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => L ((x + t • y) ^ (m + 1))) ((m + 1) * L (y * (x + t • y) ^ m)) t := by
  induction m generalizing L with
  | zero => simpa using (hasDerivAt_id t).mul_const (L y)
  | succ m h =>
    convert (h (L ∘ₗ LinearMap.mulLeft ℝ x)).fun_add ((hasDerivAt_id t).fun_mul (h (L ∘ₗ LinearMap.mulLeft ℝ y))) using 1
    · ext t; simp [pow_succ' _ (m + 1), add_mul]
    · have : L (y * (x + t • y) ^ (m + 1)) = L (x * (y * (x + t • y) ^ m)) + t * L (y * (y * (x + t • y) ^ m)) := by
        rw [pow_succ', mul_left_comm, add_mul]; simp
      simp [this]; ring

@[fun_prop] theorem continuous_pow (L : R →ₗ[ℝ] ℝ) (x y : R) : ∀ m : ℕ, Continuous fun t : ℝ => L ((x + t • y) ^ m)
  | 0 => by simpa using continuous_const
  | m + 1 => continuous_iff_continuousAt.2 fun t => (hasDerivAt_pow L x y m t).continuousAt

theorem add_pow_of_sq {y : R} (z : y ^ 2 = 0) (x : R) : ∀ m : ℕ, (x + y) ^ (m + 1) = x ^ (m + 1) + (m + 1 : ℝ) • (y * x ^ m)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, add_pow_of_sq z x m]; simp only [Algebra.smul_def, map_add, map_natCast, map_one]; push_cast
    linear_combination (m + 1) * x ^ m * z

theorem sum_pow_card (z : ∀ a, ω a ^ 2 = 0) (s : Finset α) : (∑ a ∈ s, ω a) ^ #s = ((#s)! : ℝ) • ∏ a ∈ s, ω a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s n h =>
    have : (∑ a ∈ s, ω a) * ∏ a ∈ s, ω a = 0 := by
      rw [sum_mul]; exact sum_eq_zero fun b m => by rw [← mul_prod_erase _ _ m, ← mul_assoc, ← sq, z, zero_mul]
    rw [sum_insert n, card_insert_of_notMem n, add_comm, add_pow_of_sq (z a), pow_succ', h]
    simp [this, n, Nat.factorial_succ, mul_smul]

theorem tendsto_add_sum_pow (z : ∀ a, ω a ^ 2 = 0) (s : Finset α) (L : R →ₗ[ℝ] ℝ) (x : R) (m : ℕ) :
    Tendsto (fun t : ℝ => L ((x + t • ∑ a ∈ s, ω a) ^ (m + #s)) / (m + #s)! / t ^ #s) atTop (𝓝 (L ((∏ a ∈ s, ω a) * x ^ m) / m !)) := by
  classical
  induction s using Finset.induction generalizing L m with
  | empty => simp
  | insert a s n h =>
    have := ((h L (m + 1)).div_atTop tendsto_id).add (h (L ∘ₗ LinearMap.mulLeft ℝ (ω a)) m)
    rw [zero_add, add_right_comm] at this; rw [prod_insert n, mul_assoc]
    refine this.congr' ((eventually_gt_atTop 0).mono fun t p => ?_)
    simp only [sum_insert n, card_insert_of_notMem n]
    rw [add_comm (ω a), smul_add, ← add_assoc, ← add_assoc, add_pow_of_sq (y := t • ω a) (by simp [smul_pow, z])]
    simp [Nat.factorial_succ, pow_succ t]; field_simp

end Maass.Invariance
