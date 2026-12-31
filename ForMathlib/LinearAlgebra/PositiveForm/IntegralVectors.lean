import ForMathlib.LinearAlgebra.Denominator.Basic
import ForMathlib.LinearAlgebra.Integral.IntegerMatrix
import ForMathlib.Analysis.SumBounds
import ForMathlib.LinearAlgebra.PositiveForm.Basic
import ForMathlib.LinearAlgebra.MatrixPolynomial
import ForMathlib.LinearAlgebra.Rank.Basic
import ForMathlib.Compatibility02.LemmasPart02
later_mathlib

theorem Int.abs_cast_le_sq (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  exact_mod_cast Int.natCast_natAbs m ▸ Int.natAbs_le_self_sq m

namespace Matrix

variable {ι κ : Type*} [Fintype ι] {Y : Matrix ι ι ℝ}

end Matrix
