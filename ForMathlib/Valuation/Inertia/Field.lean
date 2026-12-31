import ForMathlib.CommutativeAlgebra.IntegralExtension.DualBases
import ForMathlib.Derivation.Generators
import ForMathlib.CommutativeAlgebra.Etale.UnramifiedNormal
import ForMathlib.CommutativeAlgebra.Etale.Coordinates
import ForMathlib.PowerSeries.Adic
import ForMathlib.Field.Automorphism.Steinitz
import ForMathlib.Field.FiniteExtension.TraceDual
import ForMathlib.Valuation.Inertia.Lift
import ForMathlib.Valuation.Discrete.Order
import ForMathlib.Valuation.AbsoluteValue.Real
import ForMathlib.Valuation.AbsoluteValue.Basic
import ForMathlib.CommutativeAlgebra.IntegralExtension.Basic
later_mathlib

open MulAction MulSemiringAction

variable {E Ω G : Type*} [Field E] [Field Ω] [Algebra E Ω] [Algebra.IsAlgebraic E Ω] [Group G]
  [MulSemiringAction G Ω]
