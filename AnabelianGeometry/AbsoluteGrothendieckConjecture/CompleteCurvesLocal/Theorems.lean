import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CompleteCurveRecognition.TheoremsFromClasses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CompleteCurveRecognition.WeightsFromJets
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.ActionOnForm
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightOneDimension.Dimension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.RatioField.FixedField
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.RatioField.RiemannHurwitz
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightOneInjectivity.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.Clifford
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.Level
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.CurveComparison
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.PuncturedCurveTower.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerPoints.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerTransport.Main

namespace AbsoluteGrothendieck.ClosedSurfaceTowers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
variable (p : ℕ) [Fact p.Prime]

theorem unramifiedQuotientGenusBound_holds₂ : QuotientBoundByGenus p := Cv.unramifiedQuotientGenusBound_holds p
theorem closedSurfaceTowers_Dim : DimensionStatement p := WeightOneDimension.formSpaceDimEqGenus_holds p
theorem closedSurfaceTowers_Plus : PuncturedCurveFullTower p := PuncturedCurveTower.puncturedCurveFullTower_of_galoisTheory (closedSurfaceTowers_Gal p)
theorem closedSurfaceTowers_Inj : DifferentialInjective p := WeightOneInjectivity.differentialInjective_of_fullTower (p := p) (closedSurfaceTowers_Plus p)
theorem closedSurfaceTowers_Fix : FixedElementsStatement p := RatioFieldCharacters.fixedFieldIsRatioField_of_dim (p := p) (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Om p) (closedSurfaceTowers_Inj p) (closedSurfaceTowers_Dim p)
theorem closedSurfaceTowers_Lev : LevelStatement p := TowerLevelForms.levelGenusAndPoints_of_dim (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Om p) (closedSurfaceTowers_Inj p) (closedSurfaceTowers_Dim p)
theorem closedSurfaceTowers_Same : CurveUniqueness p := TowerLevelForms.curveUniqueness_of_ratioField (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Om p) (closedSurfaceTowers_Fix p) (closedSurfaceTowers_Lev p)
theorem closedSurfaceTowers_RH : RiemannHurwitzFormula p := RatioFieldCharacters.riemannHurwitzFormula_of_galoisTheory (p := p) (closedSurfaceTowers_Gal p)
theorem closedSurfaceTowers_Last : FullTowerIsCurveTower p := CompleteCurveRecognition.as_last (closedSurfaceTowers_Gal p) (unramifiedQuotientGenusBound_holds₂ p)
theorem closedSurfaceTowers_End : CurveOfOpenAndPoints p := CompleteCurveRecognition.as_end (closedSurfaceTowers_Same p) (closedSurfaceTowers_Fix p) (closedSurfaceTowers_Lev p) (closedSurfaceTowers_RH p) (closedSurfaceTowers_Last p)
theorem localTheoremConverse_holds : LocalTheoremConverse p := Cv.localTheoremConverse_holds₅ p
theorem towerPointsAtClasses_classPointsOfHypotheses : Pt.ClassPointsOfHypotheses p := Pt.pt_main
end AbsoluteGrothendieck.ClosedSurfaceTowers
