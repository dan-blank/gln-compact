import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

open Polynomial

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

abbrev RationalBaseField₂ (k0 : Type) {Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] (y : Kt) :
    IntermediateField k0 Kt := IntermediateField.adjoin k0 {y}

def OrdOne {F : Type} [Field F] (v : ValuationSubring F) (t : F) : Prop :=
  v.valuation t < 1 ∧ ∀ a : F, v.valuation a < 1 → v.valuation a ≤ v.valuation t

end InverseFrobeniusLinearOrders
end G
end PadicSections
