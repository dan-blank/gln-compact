import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B

variable {k N : Type} [Field k] [Field N] [Algebra k N]

def divisorShiftAt (x : HPlace k N) (E : HDiv k N) : HDiv k N := E - E.deg • Finsupp.single x 1

end MarkedCurveModel
end G
end PadicSections
