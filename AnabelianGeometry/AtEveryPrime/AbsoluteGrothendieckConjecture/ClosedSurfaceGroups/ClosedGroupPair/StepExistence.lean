import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair.StepExistence
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair.PullbackForms



namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.W72
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepsExist_of_existence_atEveryPrime (hE : ClosedGroupDataExistAtEveryPrime p) (hM : EmbeddingStatement p) (hP : TransportsAndPairsExistAtEveryPrime p) : StepsExistAtEveryPrime p :=
  Sex.step_existence_holds_atEveryPrime p hE hM hP

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.W72

