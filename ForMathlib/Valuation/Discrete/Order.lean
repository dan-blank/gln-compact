import ForMathlib.CommutativeAlgebra.Generators
import ForMathlib.Valuation.Basic
import ForMathlib.Valuation.Discrete.Basic
later_mathlib

namespace FunctionField

open WithZero

variable {K : Type*} [Field K]

open Classical in
noncomputable def _root_.ValuationSubring.discreteValuation (O : ValuationSubring K) :
    Valuation K ℤᵐ⁰ :=
  if _ : IsDiscreteValuationRing O then (IsDiscreteValuationRing.maximalIdeal O).valuation K else 1

noncomputable def ord (O : ValuationSubring K) (f : K) : ℤ := O.discreteValuation.ord f

variable {O : ValuationSubring K} {e e' : ℤ} {f g π : K}

variable [IsDiscreteValuationRing O]

end FunctionField
