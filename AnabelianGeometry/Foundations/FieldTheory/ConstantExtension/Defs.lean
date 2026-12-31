import Mathlib
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

def FiniteZerosAndPoles : Prop :=
  ∀ (k M : Type) [Field k] [Field M] [Algebra k M], Finite k → B.IsFunField k M →
    ∀ x : M, x ≠ 0 → {v : ValuationSubring M | v ≠ ⊤ ∧ v.valuation x ≠ 1}.Finite

end KummerReductionSourceData
end G
end PadicSections
