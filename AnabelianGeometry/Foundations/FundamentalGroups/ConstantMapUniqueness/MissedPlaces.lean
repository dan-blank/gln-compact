import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

noncomputable section

namespace PadicSections
namespace G
namespace HitPointsOnLine

variable {p : ℕ} [Fact p.Prime]

local notation "LL" => HE.Cl (RatFunc (ZMod p))

end HitPointsOnLine
end G
end PadicSections
