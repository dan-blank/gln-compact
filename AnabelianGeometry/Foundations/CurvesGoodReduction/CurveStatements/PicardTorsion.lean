import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.DivisorClasses
import AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements

universe u

namespace PadicSections
namespace V

open B

def IsConstantFieldExtension (k F K F' : Type u) [Field k] [Field F] [Field K] [Field F'] [Algebra k F]
    [Algebra k K] [Algebra K F'] [Algebra F F'] : Prop :=
  IntermediateField.adjoin K (Set.range (algebraMap F F')) = ⊤ ∧
    ∀ s : Finset F, LinearIndependent k (fun x : s => (x : F)) →
      LinearIndependent K (fun x : s => algebraMap F F' x)

end V
end PadicSections
