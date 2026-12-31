import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs
import AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace HitPointsOnLine

variable {p : ℕ} [Fact p.Prime]

local notation "LL" => HE.Cl (RatFunc (ZMod p))

end HitPointsOnLine
end G
end PadicSections
