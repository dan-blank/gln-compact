import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.ClassTheorems
import AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses
variable (p : ℕ) [Fact p.Prime]

theorem closedModCusps_one : L0.OneCaseStatement p := oneCuspOpenSubgroup_of_oneCuspSectionProperties p (AbsoluteGrothendieck.DepthThreeToAllJets.oneCuspSectionProperties_holds p)

end AbsoluteGrothendieck.ClosedSurfaceClasses
