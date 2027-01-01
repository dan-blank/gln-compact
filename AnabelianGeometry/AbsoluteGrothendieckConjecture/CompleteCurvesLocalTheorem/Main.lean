import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Generators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.WeightOneCoordinates
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Hypotheses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Theorems
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.Openness
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.SmoothCurveNoNode
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.SenOperator
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.PullbackForms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.TransportClusters
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClassesAtPoint.ClassCocycle
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OpenSubgroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspMarking
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspDefs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.CosetSeparation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.MultiplicityDrop
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCusp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FormLeibnizRule.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PlaneDuality.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.MarkedCuspVector.FoxDerivative
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.MarkedCuspVector.Orthogonality
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.SenMatrixAtOrigin.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PlaneJets.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  ex : ClosedGroupDataExist₂ p
  cl : ClassesOfPoint p
  cu : CuspStatement p
  iso : KernelClassesInvariant p
  step : StepProperties p
  one : OneCaseStatement p
  dict : EigensectionDictionary p
  uex : ClosedSurfaceClasses.Up.L0.MarkedGroupDataExist₂ p
  upper_classesOfPoint : ClosedSurfaceClasses.Up.L0.ClassesOfPoint p
  kernelClassesInvariantGenusZero : ClosedSurfaceClasses.Up.L0.KernelClassesInvariant p
  gr : ClosedSurfaceClasses.Up.L0.GradedOrGrowthStatement p
  uu : ClosedSurfaceClasses.Up.L0.TranslatesHaveSameClasses p
  lg : ClosedSurfaceClasses.Up.ConstantClassPlane.PlaneSplittingModCuspVector p

theorem completeCurves_lagrangianKernel_holds : LagrangianKernel.kernelIsLagrangian p := LagrangianKernel.lagrangianKernel_holds p
theorem dualityThetaCompatibility_holds₃ : ClosedSurfaceClasses.Up.L0.DualityThetaCompatibility p := FormLeibnizRule₂.dualityThetaCompatibility_holds₂ p
theorem completeCurveLocalTheorem₂_Form : OneCuspConstantClasses.Form_Cut p := Du.plane_form_of_dualityThetaCompatibility p (dualityThetaCompatibility_holds₃ p)
theorem completeCurveLocalTheorem₂_Org : OneCuspConstantClasses.Org_Cut p := Og.senMatrixAtOrigin_of_senOperatorHypotheses p (senOperatorHypotheses_holds p)

variable {p} (h : In p)
include h
theorem completeCurveLocalTheorem₂_Om : OneCuspConstantClasses.CuspVectorLinearTermPairing p := MarkedCuspVector.markedCuspVector_of_cuspStatement p h.ex h.cu
theorem completeCurveLocalTheorem₂_Jets : OneCuspConstantClasses.Jets_Cut p := PlaneJets.planeJets_of_cuspStatement p h.cu
theorem completeCurveLocalTheorem₂_TR : TransportPreservesMultiplicity p := Tr.transportPreservesMultiplicity_holds₄ h.ex h.cl h.cu h.gr
theorem completeCurveLocalTheorem₂_TRK : TransportMatrixModCusps p := Tr.transportMatrixModCusps_holds₃ h.ex h.cl h.cu h.gr
theorem completeCurveLocalTheorem₂_Pair : TransportsAndPairsExist p :=
  TransportRankOne.Pair.pairSymmetries_holds p h.ex (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p) h.cl h.step AbsoluteGrothendieck.GaussFieldAbelConverse.tateTwistH1VanishingCp_holds₂ (completeCurveLocalTheorem₂_TR h)
theorem completeCurveLocalTheorem₂_StepEx : StepsExist p := W72.stepsExist_of_transportsAndPairsExist₂ p h.ex (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p) (completeCurveLocalTheorem₂_Pair h)
theorem completeCurveLocalTheorem₂_HI : OldEtaComponentsGrowthBound p := Q.PointsSpecialisationsForms.ClassCocycleApproximation.etaComponentsGrowthBound_of_extensionBound₂
  ⟨h.ex, W71.etaExistsUnique_holds₂ p, W71.etaEmbeddingNaturality_holds p, W71.etaBoundByIndex_holds p, W71.discFunctionProperties_holds₃ p, W71.functionsDirectSumDecomposition_holds p, W71.restrictionToSigmaRingHom_holds p, h.cl⟩ h.step
  (AbsoluteGrothendieck.L0.l0_parts p).towerOfLevels_hypotheses_hold.x2
theorem completeCurveLocalTheorem₂_One : OneCuspConstantClasses.One_Cut p := OneCuspConstantClasses.oneCusp_of_constantClassHypotheses
  ⟨h.cl, h.cu, h.dict, h.uex, h.upper_classesOfPoint, h.gr, h.lg, completeCurveLocalTheorem₂_Form p, completeCurveLocalTheorem₂_Om h, completeCurveLocalTheorem₂_Org p, completeCurveLocalTheorem₂_Jets h⟩ (completeCurves_lagrangianKernel_holds p)
theorem completeCurveLocalTheorem₂_NC : FamilyContainsLevel p :=
  OneCuspConstantClasses.familyContainsLevel_of_oneCusp h.ex h.cl h.one (completeCurveLocalTheorem₂_Pair h) (completeCurveLocalTheorem₂_TR h) (completeCurveLocalTheorem₂_TRK h) h.step (completeCurveLocalTheorem₂_One h)
theorem completeCurveLocalTheorem₂_Inp : Q.ClassHypotheses₂ p :=
  { ex := h.ex, cl := h.cl, cu := h.cu, iso := h.iso, stepEx := completeCurveLocalTheorem₂_StepEx h, step := h.step, nc := completeCurveLocalTheorem₂_NC h
    tr := completeCurveLocalTheorem₂_TR h, pair := completeCurveLocalTheorem₂_Pair h, hi := completeCurveLocalTheorem₂_HI h, uex := h.uex, upper_classesOfPoint := h.upper_classesOfPoint, gr := h.gr, uu := h.uu
    dict := h.dict, kernelClassesInvariant₂ := h.kernelClassesInvariantGenusZero, b0 := senOperatorHypotheses_holds p }
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
