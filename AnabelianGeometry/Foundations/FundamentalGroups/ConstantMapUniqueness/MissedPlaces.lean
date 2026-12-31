import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts

noncomputable section

namespace PadicSections
namespace G
namespace HitPointsOnLine

variable {p : ℕ} [Fact p.Prime]

local notation "LL" => HE.Cl (RatFunc (ZMod p))

end HitPointsOnLine
end G
end PadicSections
