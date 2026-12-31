import ForMathlib.NumberTheory.ZeroFreeRegion.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta

open Complex Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Science.ZeroFreeRegion

variable {θ A D Q : ℝ} {δ : ℕ} {E : ℂ → ℂ} {b : ℕ → ℂ}

namespace IsLFunction

theorem ne_zero (h : IsLFunction θ A D Q δ E b) {s : ℂ} (hs : 1 < s.re) : E s ≠ 0 := by
  rw [h.eq_exp s hs]
  have : s - 1 ≠ 0 := by
    intro h0
    have := congrArg re h0
    simp at this
    linarith
  exact mul_ne_zero (pow_ne_zero _ this) (exp_ne_zero _)

end IsLFunction

end Science.ZeroFreeRegion
