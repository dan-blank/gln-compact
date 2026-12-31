import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaReduction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Assembly.GraphOfGroups
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Assembly.CyclotomicPower
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.EdgeClassDual.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CappedGroup.HomomorphismExtension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.ExtensionByZero
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.WeightOrthogonality
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.StableClasses.Weights
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.LinearPartMap
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.Primitivity
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.VertexStep
namespace AbsoluteGrothendieck.ClosedSurfaceGroups
open AbsoluteGrothendieck.ProPTreeDecomposition
variable (p : ℕ) [Fact p.Prime]

theorem stableClassGraphOfGroups_of_tree_properties (hTD : ExistsTreeNoPartCoboundary p) (hRE : ExistsRepresentatives p) (hV : VertexGroupsMarkedByEdges p) (hCO : ConnectednessViaSurjection p)
    (hPE : FixesEdgeAtVertex p) (hST : FixesTwoVerticesFixesEdge p) (hNE : NearOneKeepsStabilisers p) (hU : CrossingHomNeZero p) : StableClassGraphOfGroups p :=
  Top.stableClassGraphOfGroups_of_tree_steps p hTD hRE hV hCO hPE hST hNE hU (EdgeClassDual.edgeClassDual_vanishes_on_stabilizers p)

theorem stableClassCyclotomic_of_graphOfGroups (hG : StableClassGraphOfGroups p) : StableClassCyclotomic p :=
  Top.stableClassCyclotomic_of_primitive p (AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup.fr_prim_main p) (Top.hypothesesPassToOpen_holds p)
    (Top.chi0_of p (StableClasses.stableClassMemClosed_holds p) (StableClasses.elementHasWeightClosed_holds p) (StableClasses.weightsOrthogonal_closed_holds p) hG (VertexGaloisAction.sectionKeepingCuspClasses_holds p))

end AbsoluteGrothendieck.ClosedSurfaceGroups
