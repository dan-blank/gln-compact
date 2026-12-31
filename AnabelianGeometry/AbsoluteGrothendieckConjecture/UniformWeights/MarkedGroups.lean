import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInductionCapping
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TruncatedSeries.Ring
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TwistedPolynomialFunctions.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenformRestriction.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MaximalLeafSemisimplicity.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CorrectedOperator.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenbasesOnLeaves.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.LeafConclusion.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.InertiaExtension.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Statement

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.T0
variable (p : ℕ) [Fact p.Prime]

theorem w98_OTw : TwP p (c1 p) := TwistedPolynomialFunctions.tw_one p
theorem conditionPassesToClosedSubgroups_eigenbases : ConditionPassesToClosedSubgroups p (c1 p) := EigenformRestriction.cycleJetCondition_passesToClosedSubgroups p (TwistedPolynomialFunctions.tw_ind p)
theorem liftMaximalLeafCycleJetsSemisimple_holds₂ : LiftMaximalLeafCycleJetsSemisimple p := LA.liftMaximalLeafCycleJetsSemisimple_holds p
theorem w98_LB : ExistsSemisimpleCorrection p := CorrectedOperator.lb_main p
theorem w98_LC : EigenbasesOnLinesAndPlanes p := LC.lc_main p
theorem localStepAtPlace_holds₂ : LocalStepStatement p := LeafWeights.localStepAtPlace_of_eigenbases p (WeightTowerSplitting.Sub.weightSetSymmetric_holds p) (liftMaximalLeafCycleJetsSemisimple_holds₂ p) (w98_LC p) (w98_LB p)
theorem theoremUnderCondition_eigenbases_of_noNegativeWeight (hT : TM.AuxiliaryGroupStatement p) : TheoremUnderCondition p (c1 p) := LeafWeights.theoremUnderCondition_cycleJets p (WeightTowerSplitting.Sub.weightSetSymmetric_holds p) (localStepAtPlace_holds₂ p) hT
theorem weightCondition_eigenbases_of_noNegativeWeight (hT : TM.AuxiliaryGroupStatement p) (hD : DemushkinAllQuotientsSurfaceGroups p) : WcP p (c1 p) := weightCondition_of_theoremUnderCondition p _ hD (theoremUnderCondition_eigenbases_of_noNegativeWeight p hT)
theorem allMarked_eigenbases_of_weightCondition (hW : WcP p (c1 p)) : AllP p (c1 p) :=
  UniformWeightsAssembly.allMarked_of_cappingForCondition p _ (conditionPassesToQuotients_eigenbases p) (w98_OR p) (w98_OTw p) (conditionPassesToClosedSubgroups_eigenbases p) (capping_eigenbases_of_weightCondition p hW)
end AbsoluteGrothendieck.UniformWeights
