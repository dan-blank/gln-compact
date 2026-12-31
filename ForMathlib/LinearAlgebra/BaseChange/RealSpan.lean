import ForMathlib.LinearAlgebra.BaseChange.Basic

open Matrix

namespace Submodule

variable {ι κ : Type*} {U : Submodule ℚ (ι → ℚ)} {a : ι → ℚ}

variable [Fintype ι]

theorem realSpan_map (A : Matrix κ ι ℚ) :
    (U.map A.mulVecLin).realSpan = U.realSpan.map (A.map ((↑) : ℚ → ℝ)).mulVecLin :=
  piBaseChange_map ℝ U A

end Submodule
