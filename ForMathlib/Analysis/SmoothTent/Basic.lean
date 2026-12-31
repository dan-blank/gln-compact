import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import ForMathlib.Analysis.SmoothTent.Defs

open Finset

namespace Science.ContourModels.Lines

theorem tent_eq_zero {u : ℝ} (h : 1 ≤ |u|) : tent u = 0 := by
  rcases le_abs'.1 h with h | h
  · rw [tent, Real.smoothTransition.zero_of_nonpos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  · rw [tent, Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le h, sub_self]

theorem contDiff_tent (j : ℕ) : ContDiff ℝ j tent :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub Real.smoothTransition.contDiff

end Science.ContourModels.Lines
