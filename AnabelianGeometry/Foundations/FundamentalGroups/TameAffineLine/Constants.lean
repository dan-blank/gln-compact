import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section
namespace PadicSections
namespace G

open Polynomial

variable (F : Type) [Field F]

abbrev ConstantsAlgClosure : IntermediateField F (HE.Cl (RatFunc F)) := algebraicClosure F (HE.Cl (RatFunc F))

instance isAlgClosed_constantsAlgClosure : IsAlgClosed (ConstantsAlgClosure F) := IsAlgClosure.isAlgClosed F

variable {F}

end G
end PadicSections
