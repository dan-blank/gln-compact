import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.MaximalFamily
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.Rigidity
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.FrattiniLevels
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.SmoothFibreTower
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.FixedLevels
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.Transport
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.InvariantFiltration
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.CompletionCharts
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.AverageExtension
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.Projection
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.ProjectionRetraction
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.ProjectionSymmetry
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.ProjectionNeighbourhood
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.EquivariantDescent
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.Adjunction
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.FixedPoints
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.RestrictedAction
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.Growth
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.GenusOneLevels
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Graphs.Shape
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Assembly.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Main

namespace ProPGrothendieck.SurfaceActionLimitTower.J
open ProPGrothendieck.SenTheoryCharts
theorem chartFormLimit_of_chartMatrixFunction : SenTheoryCharts.PlaceValuesAndConjugacy → C.GridRelationsBaseChange → C.RelationMatrixOfFrame → SurfaceActionWeightCriterion.SystemsCocyclesSecondHomology → SurfaceActionWeightCriterion.DecompositionLocalConj → SurfaceActionWeightCriterion.HomActionMatrixExists → SurfaceActionWeightCriterion.FibreAtEachPlace → PeriodMatrixExists → ChowFormLimitsAgree → PeriodRigidity → DeepLayerFormTransport → FIL → ChartMatrixFunction → ChartFormLimit :=
  fun _ jb nr sy lo ro br am lc ri tr fi ph => chartFormLimit_of_chartFrameProjector (normalisedFormsLimit_of_inputs br lc ph) (normalisedFormsMoved_of_inputs sy lo br am ri tr) openGroupOverLine_holds jb nr sy ro br am fi
theorem sharpCount_of_flowExistence : NodalCurveReduction.FlowExistence → SharpCount₂ := NodalCurveReduction.nonBridge_stabilized_and_pow_le_card_stabilizer
theorem j_head (ht : PadicSimpsonCocycles.CornerIsLinearForm) (fb : PadicSimpsonCocycles.CocycleSpanRankAndBound) (hc : SurfaceActionWeightCriterion.CornerGermSemilinear) (sy : SurfaceActionWeightCriterion.SystemsCocyclesSecondHomology) (wk : SurfaceActionWeightCriterion.WeightSpaceProperties) (kt : SurfaceActionWeightCriterion.CurveGroupComparison) (ts : SurfaceActionWeightCriterion.FibreTransport) (tw : SurfaceActionWeightCriterion.SmoothFibreTower) (lo : SurfaceActionWeightCriterion.DecompositionLocalConj) (ro : SurfaceActionWeightCriterion.HomActionMatrixExists) (se : SurfaceActionWeightCriterion.SenOperatorWeightCriterion) (pf : SurfaceActionWeightCriterion.BaseCoordinateStatement) (br : SurfaceActionWeightCriterion.FibreAtEachPlace)
    (jb : C.GridRelationsBaseChange) (nr : C.RelationMatrixOfFrame) (en : C.allTowerConclusion) (flo : NodalCurveReduction.FlowExistence) (sum : NodalCurveReduction.GraphSumStatement) (cov : NodalCurveReduction.CoveringStatement₂) (cpl : NodalCurveReduction.AuxiliaryGraphStatement) (quo : NodalCurveReduction.QuotientStatement) (deep : NodalCurveReduction.DeepLayerStatement) (nrm : NodalCurveReduction.FunctionAndNormValues₂) (gen : NodalCurveReduction.DualisingSheafSections)
    (ine : NodalCurveReduction.InertiaAtMarkedPoint) (d0 : NodalCurveReduction.NodalLayerExists) (d1 : NodalCurveReduction.NodalLayerPointsFunctions) (d2 : NodalCurveReduction.NodalLayerDegrees) (d6 : NodalCurveReduction.NodalLayerChowForm) (chx : LayerChowDataExists) (lcs : ChowFormLimitsAgree) : SurfaceActionWeightCriterion.SurfaceActionCore := by
  have am := periodMatrixExists_of ev_holds₂ ht fb hc sy
  have ri := j_rig A.a_head.2.2.2.2.1 lcs
  have tr := smoothFibreTransport_of ev_holds₂ kt ht fb sy ts
  have fi := j_fil ex_holds₂ la_holds₂ ev_holds₂ ku_holds₂ mo_holds₂ be_holds ch_holds₂
  have fa := fixedPointElementsNodalImage_of nrm gen
  have fn := nodalCurveFixedElements_of_genusGrowth cov quo (sharpCount_of_flowExistence flo) genusGrowthRamifiedEdges_holds flowOverEdgeExists_holds (genusOneLevels_of_genusGrowthRamifiedEdges cov (NodalCurveReduction.sharpCount_of_flowExistence_cov flo cov) cpl quo (sharpCount_of_flowExistence flo) sum genusGrowthRamifiedEdges_holds) fa
  exact weight_criterion_step_of_layer_chow_data ev_holds₂ cv_holds₂ pf br chx (chartsAsValueSets_of ev_holds₂ A.a_head.2.2.2.2.2.2.2.2.2.2.2.2.1) (chartFormLimit_of_chartMatrixFunction ev_holds₂ jb nr sy lo ro br am lcs ri tr fi (j_phi sy wk lo ro se fi)) (j_eq jb lo br am ri tr)
    fun p _ Y => ⟨j_lev sy p Y, smt_of_kt_of_tw kt tw p Y, j_fix fa fn deep ine d0 d1 d2 d6 p Y, fun k _ _ _ => en p k Y.Q _ _⟩
end ProPGrothendieck.SurfaceActionLimitTower.J
