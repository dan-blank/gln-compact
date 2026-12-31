import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

namespace PadicSections
namespace G

noncomputable def glCst (ka K : Type) [Finite ka] [Field K] : Subfield (AlgebraicClosure K) :=
  Subfield.closure (constSet ka (AlgebraicClosure K))

theorem glCst_le (ka K : Type) [Finite ka] [Field K] :
    glCst ka K ≤ (ConstantFieldCompositum₃ ka K).toSubfield :=
  Subfield.closure_le.2 (IntermediateField.subset_adjoin K _)

end G
end PadicSections
