import Mathlib
import AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.GenericCurveStatement
import AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Defs
import AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.Polynomial
import AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.InversionSubstitution

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

section
variable (F : Type) [Field F] [Fintype F] [CharP F 2] (c d : F)

abbrev kloostermanGenericParam : RatFuncClosure F := algebraMap F (RatFuncClosure F) c + algebraMap F (RatFuncClosure F) d * HE.ratFuncVariableInClosure (F := F)

end

end G
end PadicSections
