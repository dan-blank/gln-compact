import GaussianModel.MaassForms.Variety.Defs

namespace Maass.Cut
open Filter Topology Finset Real
open scoped Nat

section
variable {I : Type*} {l : Filter I} {ε : I → ℝ} {j : I → ℕ} {τ : ℝ} (e : Tendsto ε l (𝓝 0)) (t : Tendsto (fun n => j n * ε n) l (𝓝 τ))
include e t

theorem tendsto_sub (r : ℕ) : Tendsto (fun n => (j n - r : ℕ) * ε n) l (𝓝 τ) := by
  have : Tendsto (fun n => (min (j n) r : ℕ) * ε n) l (𝓝 0) := bdd_le_mul_tendsto_zero (b := 0) (B := (r : ℝ)) (by simp) (by simp) e
  convert t.sub this using 2
  · rw [← sub_mul, ← Nat.cast_sub (by simp), tsub_min]
  · simp

theorem tendsto_choose (r : ℕ) : Tendsto (fun n => (j n).choose r * ε n ^ r) l (𝓝 (τ ^ r / r !)) := by
  induction r with
  | zero => simpa using tendsto_const_nhds
  | succ r h =>
    convert (h.mul (tendsto_sub e t r)).div_const (r + 1) using 2 with n
    · have := congrArg (Nat.cast (R := ℝ)) ((j n).choose_succ_right_eq r)
      push_cast at this
      rw [eq_div_iff (by positivity)]
      linear_combination ε n ^ (r + 1) * this
    · push_cast [Nat.factorial_succ]; field_simp; ring

theorem tendsto_pow : Tendsto (fun n => (1 + ε n) ^ j n) l (𝓝 (exp τ)) := by
  have o : Tendsto (1 + ε ·) l (𝓝 1) := by simpa using e.const_add 1
  have := (t.mul ((continuousAt_dslope_same.2 (differentiableAt_log one_ne_zero)).tendsto.comp o)).rexp
  simp only [dslope_same, deriv_log, inv_one, mul_one] at this
  refine this.congr' ((o.eventually_const_lt one_pos).mono fun n p => ?_)
  have := sub_smul_dslope log 1 (1 + ε n)
  simp only [add_sub_cancel_left, smul_eq_mul, log_one, sub_zero] at this
  simp [mul_assoc, this, exp_nat_mul, exp_log p]

theorem tendsto_pow_neg : Tendsto (fun n => (1 - ε n) ^ j n) l (𝓝 (exp (-τ))) :=
  tendsto_pow (ε := (-ε ·)) (by simpa using e.neg) (by simpa using t.neg)

end

variable {τ y θ : ℝ}

theorem hasSum_exp (τ : ℝ) : HasSum (fun r : ℕ => τ ^ r / r !) (exp τ) := exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp τ

theorem hasSum_falling (τ : ℝ) (m : ℕ) : HasSum (fun r : ℕ => τ ^ r / r ! * ∏ i ∈ range m, (r - i : ℝ)) (τ ^ m * exp τ) := by
  induction m with
  | zero => simpa using hasSum_exp τ
  | succ m h =>
    rw [← hasSum_nat_add_iff' 1]
    convert h.mul_left τ using 2 with r
    · simp [prod_range_succ', Nat.factorial_succ]; field_simp; ring
    · simp [prod_range_succ']; ring

theorem hasSum_poly (τ a b c d : ℝ) : HasSum (fun r : ℕ => τ ^ r / r ! * (a + b * (r - τ) + c * (r - τ) ^ 2 + d * (r - τ) ^ 4))
    ((a + c * τ + d * (3 * τ ^ 2 + τ)) * exp τ) := by
  have h (m c) := (hasSum_falling τ m).mul_left c
  convert ((((h 0 (a - b * τ + c * τ ^ 2 + d * τ ^ 4)).add (h 1 (b + c * (1 - 2 * τ) + d * (1 - 4 * τ + 6 * τ ^ 2 - 4 * τ ^ 3)))).add
    (h 2 (c + d * (7 - 12 * τ + 6 * τ ^ 2)))).add (h 3 (d * (6 - 4 * τ)))).add (h 4 d) using 1
  · ext r; simp only [prod_range_succ, prod_range_zero]; push_cast; ring
  · ring

theorem tendsto_tail (t : 0 ≤ τ) (l : 1 ≤ y) : Tendsto (fun m => y ^ m * (exp τ - ∑ r ∈ range m, τ ^ r / r !)) atTop (𝓝 0) := by
  have h (τ m) := (hasSum_nat_add_iff' m).2 (hasSum_exp τ)
  refine squeeze_zero (fun m => ((h τ m).mul_left _).nonneg fun _ => by positivity)
    (fun m => hasSum_le (fun r => ?_) ((h τ m).mul_left _) (h (y * τ) m)) (by simpa using (hasSum_exp (y * τ)).tendsto_sum_nat.const_sub (exp (y * τ)))
  rw [mul_pow, mul_div_assoc]
  gcongr; simp

end Maass.Cut
