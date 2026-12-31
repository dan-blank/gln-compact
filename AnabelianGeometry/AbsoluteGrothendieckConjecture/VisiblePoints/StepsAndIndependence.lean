import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.ClassesAndPoints
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPointComparison
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.ClosedForms.EndomorphismKillingEta
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Pairs.TwistedInvariants
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.Relator
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.CuspClasses.Independence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.EigensectionValues.ClusterLimit
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.EigensectionValues.ComponentsOfEta
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.EigensectionValues.LatticeMatricesAgree
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.DepthZeroSteps.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.CoverMultiplicities.Main

namespace AbsoluteGrothendieck.W80
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem stepProperties_holds₅ : StepProperties p := W72.stepProperties_of_inputs p (w71_Ex p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p)
  (eigenbasisBaseChange_holds p) (classesOfPoint_holds₂ p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p) (etaBoundByIndex_holds p)
theorem commutingEndomorphismKillsPoint_holds : CommutingEndomorphismKillsPoint p := Clo.commutingEndomorphismReduction_holds p (w71_Ex p) (etaExistsUnique_holds₂ p) (classesOfPoint_holds₂ p) (etaBoundByIndex_holds p) (denseArithmeticFormsExist_holds p)
theorem eigensectionValueClusterLimit_holds : EigensectionValueClusterLimit p := Span.eigenbasisSplittingReduction_holds p (w71_Ex p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p)
  (eigenbasisBaseChange_holds p) (classesOfPoint_holds₂ p) (stepProperties_holds₅ p)
theorem curveUniqueness_holds : CurveUniqueness p := Span.same_main p (w71_Ex p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (classesOfPoint_holds₂ p)
theorem eigensectionValuesAtZero_holds : EigensectionValuesAtZero p := Span.eigensectionValuesAtZero_of_hypotheses p (w71_Ex p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (classesOfPoint_holds₂ p) (restrictionEquivariance_holds p)
  (etaExistsUnique_holds₂ p) GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ (higgsComponentsHolomorphic_holds p) (pureWeightJetsOnSigma_holds p) (w71_Cont p)
theorem oneStepClusters_holds₃ : StepZeroStatement p := Mult.step0_main p (w71_Ex p) (gaussFieldIsometricEmbeddings_holds₂ p)
theorem coverMultiplicityFullLattice_holds : CoverMultiplicityFullLattice p := Mu.mult80_main p (w71_Ex p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p)
  (eigenbasisBaseChange_holds p) (classesOfPoint_holds₂ p) (stepProperties_holds₅ p) (oneStepClusters_holds₃ p)
end AbsoluteGrothendieck.W80
