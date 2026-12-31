import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.GraphFundamentalGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GluingAndThickness
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Main

namespace AbsoluteGrothendieck.NodalDataConverse
variable (p : ℕ) [Fact p.Prime]

theorem vertex_curve_local_property_holds : Loc_Cut p := Lc.lc_loc (MarkedGraphOfGroups.induced_isomorphism_inputs_hold p) (SmoothCurveNoNode.curveGroupIsMarkedExtension_holds p (MarkedGraphOfGroups.nodeGivesBranchPoint_holds₂ p))
theorem edge_group_property_holds : Edge_Cut p := Lc.lc_edge (MarkedGraphOfGroups.parameterKummerCocycle_holds₂ p)
end AbsoluteGrothendieck.NodalDataConverse
