import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.HyperbolicCurves

noncomputable section

namespace PadicSections
namespace G

def closureConstantSubfield (ka K : Type) [Finite ka] [Field K] : Subfield (AlgebraicClosure K) :=
  Subfield.closure (constSet ka (AlgebraicClosure K))

end G
end PadicSections

end
