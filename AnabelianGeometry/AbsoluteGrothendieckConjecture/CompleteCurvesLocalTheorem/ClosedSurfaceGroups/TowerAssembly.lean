import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.ChowForm
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Visibility.VisiblePoints
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Visibility.PairsFixingClass
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Visibility.EtaClosed
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Lattice.LatticeSpan
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FixedWeightOneVectors.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Forms

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem surfaceWeightOneVector_holds : SurfaceWeightOneVector p := Hi.hc_main

variable {p}
theorem inC_of_classHypotheses₂ (h : ClassHypotheses₂ p) : PointsSpecialisationsForms.InC p :=
  ⟨h.ex, etaExistsUnique_holds₂ p, etaEmbeddingNaturality_holds p, etaBoundByIndex_holds p, discFunctionProperties_holds₃ p, functionsDirectSumDecomposition_holds p, restrictionToSigmaRingHom_holds p, h.cl⟩
theorem closedFormWeightSeparation_of_classHypotheses₂ (h : ClassHypotheses₂ p) : W80.ClosedFormWeightSeparation p := W80.Clo.gaussPointClosednessProperty_holds p h.ex (etaExistsUnique_holds₂ p) h.cl
theorem top_Vis (h : ClassHypotheses₂ p) (hR : LevelEtaRankOne p) (hI : W80.I_Cut p) : W80.EveryPointVisible p :=
  W80.V.gaussPointVisibilityProperty_holds p h.ex (etaExistsUnique_holds₂ p) h.cl hR h.step
    (W80.Clo.gaussPointAuxiliaryProperty_holds₂ p h.ex (etaExistsUnique_holds₂ p) h.cl (etaBoundByIndex_holds p) (denseArithmeticFormsExist_holds p))
    (W80.Ps.ps_main p h.ex h.cl h.tr h.pair h.step) hI (closedFormWeightSeparation_of_classHypotheses₂ h)
    (W80.Clo.gaussPointSecondAuxiliaryProperty_holds p h.cl hR (closedFormWeightSeparation_of_classHypotheses₂ h) (AbsoluteGrothendieck.W80.isometryFixesDerivationKernel_holds p))
theorem abelRelationAnyGenus_of_abelRelation₄ (h : ClassHypotheses₂ p) (hR : LevelEtaRankOne p) (h0 : AbelRelation p) : AnyGenusAbelChow.AbelRelationAnyGenus p :=
  LevelTower.AbelRelationFiniteExtension.abelRelationAnyGenus_of_abelRelation₃ (inC_of_classHypotheses₂ h) (AbsoluteGrothendieck.PointsSpecialisationsForms.gaussFieldCocycleHypotheses_holds p) hR h0
theorem chowFormAnyGenus_of_abelRelation₄ (h : ClassHypotheses₂ p) (hR : LevelEtaRankOne p) (h0 : AbelRelation p) : AnyGenusAbelChow.ChowFormAnyGenus p :=
  LevelTower.AbelRelationFiniteExtension.chowFormAnyGenus_of_abelRelation₃ (inC_of_classHypotheses₂ h) (AbsoluteGrothendieck.PointsSpecialisationsForms.gaussFieldCocycleHypotheses_holds p) hR h0
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
