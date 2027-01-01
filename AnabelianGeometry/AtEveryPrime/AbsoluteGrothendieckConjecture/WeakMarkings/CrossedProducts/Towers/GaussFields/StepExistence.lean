import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.StepExistence
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.AlgebraicForms



namespace AbsoluteGrothendieck.WeakMarkings.U.W72
open AbsoluteGrothendieck.L0 (EmbeddingStatement)
open AbsoluteGrothendieck.WeakMarkings.U.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepsExist_of_embeddings_of_transports_atEveryPrime (hE : GaussFieldDataExistenceAtEveryPrime p) (hM : EmbeddingStatement p) (hP : TransportsAndPairsExistAtEveryPrime p) : StepsExistAtEveryPrime p :=
  Sex.stepsExist_of_hypotheses_holds_atEveryPrime p hE hM hP

end AbsoluteGrothendieck.WeakMarkings.U.W72

