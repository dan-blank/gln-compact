import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ClosedGroupPair.PullbackForms

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.W72
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepsExist_of_existence (hE : ClosedGroupDataExist p) (hM : EmbeddingStatement p) (hP : TransportsAndPairsExist p) : StepsExist p :=
  Sex.step_existence_holds p hE hM hP

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.W72
