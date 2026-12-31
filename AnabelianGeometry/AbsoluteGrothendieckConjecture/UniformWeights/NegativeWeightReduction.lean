import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MarkedGroups
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TreeAndVertexCurves

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.T0
variable (p : ℕ) [Fact p.Prime]


variable (hD : DemushkinAllQuotientsSurfaceGroups p)
include hD
theorem weightCondition_eigenbases_of_surface_quotients : WcP p (c1 p) := weightCondition_eigenbases_of_noNegativeWeight p (TM.noNegativeWeightOfEigenbases_holds p) hD
theorem allMarked_eigenbases_of_surface_quotients : AllP p (c1 p) := allMarked_eigenbases_of_weightCondition p (weightCondition_eigenbases_of_surface_quotients p hD)
end AbsoluteGrothendieck.UniformWeights
