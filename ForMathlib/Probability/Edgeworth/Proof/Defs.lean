import ForMathlib.Complements

open ProbabilityTheory

namespace Science.Edgeworth

noncomputable def expansionCharFun (a κ t : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) ^ 2 / 2) * (1 + a * (Complex.I * t) + κ * (Complex.I * t) ^ 3 / 6)

noncomputable def fejerKernel (u : ℝ) : ℝ := Real.sinc (u / 2) ^ 2

end Science.Edgeworth
