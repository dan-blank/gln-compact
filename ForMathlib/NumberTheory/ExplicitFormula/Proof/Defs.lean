import ForMathlib.Complements
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace Science.ExplicitFormula

def SmallRight (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → ‖f s‖ ≤ Real.exp (C * (1 + ‖s‖) ^ (5 / 4 : ℝ))

end Science.ExplicitFormula
