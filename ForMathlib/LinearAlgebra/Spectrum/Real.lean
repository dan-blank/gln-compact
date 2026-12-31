import ForMathlib.LinearAlgebra.Spectrum.Semisimple
import ForMathlib.LinearAlgebra.PositiveForm.IntegralVectors
import ForMathlib.LinearAlgebra.Spectrum.Diagonalizable
import ForMathlib.LinearAlgebra.PositiveForm.Basic

open Polynomial

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q T T' M : Matrix ι ι ℝ} {a : ℝ} {v : ι → ℝ}

omit [DecidableEq ι] in
theorem PosDef.eq_zero_of_dotProduct_mulVec_self_eq_zero (hQ : Q.PosDef) (zero : v ⬝ᵥ Q *ᵥ v = 0) :
    v = 0 := by
  by_contra ne
  exact (hQ.dotProduct_mulVec_pos ne).ne' zero

end Matrix
