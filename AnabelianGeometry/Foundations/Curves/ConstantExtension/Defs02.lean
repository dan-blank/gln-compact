import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open HE

variable {kb F : Type} [Field kb] [Field F] [Algebra kb F]

open Classical in
def residueValue (V : B.HPlace kb F) (f : F) : kb :=
  if h : ∃ a : kb, V.1.valuation (f - algebraMap kb F a) < 1 then Classical.choose h else 0

end ConstantBaseChange
end G
end PadicSections
