import Mathlib
import ZilberPink.ModularCurvesEffective.Khovanskii.EisensteinChain

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set Module

noncomputable section

namespace J2

theorem norm_exp_twoPiI (z : ℂ) : ‖ZilberPinkModularCurves.ee z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [ZilberPinkModularCurves.ee, Complex.norm_exp]
  simp

theorem near_hi {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : ‖a‖ ≤ 1 + A := by
  have := norm_add_le (a - 1) 1
  simp only [sub_add_cancel, norm_one] at this
  linarith

theorem near_lo {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : 1 - A ≤ ‖a‖ := by
  have := norm_sub_norm_le (1 : ℂ) a
  rw [norm_sub_rev, norm_one] at this
  linarith

end J2

end

end ModularCurvesEffective.K
