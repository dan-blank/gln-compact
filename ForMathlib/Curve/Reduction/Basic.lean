import ForMathlib.Curve.Extension.Integral
import ForMathlib.Curve.Reduction.Defs
import ForMathlib.Valuation.Extension.Basic
import ForMathlib.Valuation.Gauss.Norm
import ForMathlib.Valuation.Basic
import ForMathlib.CommutativeAlgebra.Localization.UnitIn

open IsLocalRing Module

noncomputable section

namespace Curve.ConstantReduction

variable {F K : Type*} [Field F] {O : ValuationSubring F} [Field K] [Algebra F K]
  (V : ConstantReduction O K) {f g : K}

@[simp] theorem red_zero : V.red 0 = 0 := V.isAlgHomOn_red.map_zero

@[simp] theorem red_one : V.red 1 = 1 := V.isAlgHomOn_red.map_one

@[simp]
theorem red_algebraMap (a : O) :
    V.red (algebraMap O K a) = algebraMap (ResidueField O) V.Residue (residue O a) :=
  V.isAlgHomOn_red.map_algebraMap a

variable {V}

end Curve.ConstantReduction
