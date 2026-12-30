import Mathlib
import ZilberPink.ModularCurvesEffective.Khovanskii.CompactPieceEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set Module

noncomputable section

namespace J3

open J2

theorem im6 (z : ℂ) : (z / 6).im = z.im / 6 := by simp

theorem ee6 (z : ℂ) : ‖ZilberPinkModularCurves.ee z‖ = ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6 := by
  rw [norm_exp_twoPiI, norm_exp_twoPiI, ← Real.exp_nat_mul, im6]
  congr 1
  push_cast
  ring

theorem norm_exp_div_six_le_of_im_ge {z : ℂ} (h : 12 ≤ z.im) : ‖ZilberPinkModularCurves.ee (z / 6)‖ ≤ 1 / 10 ^ 5 := by
  rw [norm_exp_twoPiI, Real.exp_neg, inv_eq_one_div, im6]
  apply one_div_le_one_div_of_le (by norm_num)
  have e1 : Real.exp 12 ≤ Real.exp (2 * Real.pi * (z.im / 6)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have e2 : (27 / 10 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12
  rw [Real.exp_one_pow] at e2
  have e3 : ((12 : ℕ) : ℝ) = 12 := by norm_num
  rw [e3] at e2
  have e4 : (10 : ℝ) ^ 5 ≤ (27 / 10) ^ 12 := by norm_num
  linarith

theorem est (h0 : J0) {z : ℂ} (h : 12 ≤ z.im) :
    ‖eP z - 1‖ ≤ 120 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6 ∧ ‖eQ z - 1‖ ≤ 1200 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6 ∧
    ‖eR z - 1‖ ≤ 2520 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6 ∧ 9 / 10 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ≤ ‖sS z‖ ∧
    ‖sS z‖ ≤ 11 / 10 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ∧ ‖sS z / ZilberPinkModularCurves.ee (z / 6) - 1‖ ≤ 10 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, a4⟩ := h0.2 z (by linarith)
  rw [ee6] at a1 a2 a3 a4
  have E0 := norm_nonneg (ZilberPinkModularCurves.ee (z / 6))
  have q : 10 * ‖ZilberPinkModularCurves.ee (z / 6)‖ ^ 6 ≤ 1 / 10 := by
    have := pow_le_pow_left₀ E0 (norm_exp_div_six_le_of_im_ge h) 6
    norm_num at this
    linarith
  have t0 : ZilberPinkModularCurves.ee (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have es : ‖sS z‖ = ‖sS z / ZilberPinkModularCurves.ee (z / 6)‖ * ‖ZilberPinkModularCurves.ee (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have b1 := near_hi a4
  have b2 := near_lo a4
  refine ⟨a1, a2, a3, ?_, ?_, a4⟩
  · rw [es]; exact mul_le_mul_of_nonneg_right (by linarith) E0
  · rw [es]; exact mul_le_mul_of_nonneg_right (by linarith) E0

end J3

end

end ModularCurvesEffective.K
