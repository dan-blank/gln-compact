import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Symmetries.StepExistence
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Symmetries.PullbackForms



namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.W72
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepsExist_of_transportsAndPairsExist₃_atEveryPrime (hE : CrossedGroupDataExistAtEveryPrime p) (hM : EmbeddingStatement p) (hP : TransportsAndPairsExistAtEveryPrime p) : StepsExistAtEveryPrime p :=
  Sex.step_existence_holds₂_atEveryPrime p hE hM hP

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.W72

