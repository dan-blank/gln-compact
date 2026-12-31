import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Theorems
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.OpennessWithWeights
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateJetWeights
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.HyperplanePointClass
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.NoBranchPoint
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.RamifiedTowerPoints
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CurveTower.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CurveTower.GroupConditionEquivalence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Hyperelliptic.RatioFieldUnion.Part02

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (closedSurfaceTowers_Gal closedSurfaceTowers_Om)
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  ex : ClosedSurfaceGroupGalois.L0.ClosedGroupDataExist p
  cl : ClosedSurfaceGroupGalois.L0.ClassesOfPoint p
  pt : HyperplaneCocycleGivesClass p

theorem towerProperty_holds₂ : TowerProperty p := HyperellipticCase.towerProperty_of_riemannHurwitz (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Om p) (closedSurfaceTowers_Inj p) (closedSurfaceTowers_Dim p) (closedSurfaceTowers_RH p)
theorem curveGivesTower_holds₂ : CurveStatement p := CurveTowerFromActions.curveGivesTower_holds
theorem coreStatement_holds : CoreStatement₂ p := n_core (closedSurfaceTowers_Fix p) (closedSurfaceTowers_Lev p)
theorem classPointsOfHypotheses_holds : ClassPointsOfHypotheses p := n_pts
theorem algebraicFormsSpan_of_genusZero (h : ClosedSurfaceGroupGalois.L0.ClosedGroupDataExist p) : Pt.AlgebraicFormsSpan p := K.algebraicFormsSpan_of_existence p h
theorem hyperplanePointGivesClass_of_cocycle₂ (h : HyperplaneCocycleGivesClass p) : HyperplanePointGivesBlock p := K.hyperplanePointGivesClass_of_cocycle h
theorem complete_curve_noNode (h : In p) (hN : NodalStatement p) : SmoothCurveGroupNoNode p :=
  CurveTowerFromActions.smoothCurveGroupNoNode_of_points (curveGivesTower_holds₂ p) (towerProperty_holds₂ p) hN (coreStatement_holds p)
    (classPointsOfHypotheses_holds p h.ex h.cl (algebraicFormsSpan_of_genusZero p h.ex) (hyperplanePointGivesClass_of_cocycle₂ p h.pt))
end AbsoluteGrothendieck.ClosedSurfaceTowers.N
