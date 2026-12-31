import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.Transports.StepExistence
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.Transports.PullbackForms


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.LatticeTransports
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepsExist_of_transportsAndPairsExist₄_atEveryPrime (hE : BasicObjectsExist₂AtEveryPrime p) (hM : EmbeddingStatement p) (hP : TransportsAndPairsExistAtEveryPrime p) : StepsExistAtEveryPrime p :=
  LatticeConjugation₂.step_exists_of_pullbackForms_atEveryPrime p hE hM hP

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.LatticeTransports

end
