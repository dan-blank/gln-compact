import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import ForMathlib.Analysis.SmoothTent.Defs

open Finset

namespace Science.ContourModels.Lines

theorem contDiff_tent (j : ℕ) : ContDiff ℝ j tent :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub Real.smoothTransition.contDiff

end Science.ContourModels.Lines
