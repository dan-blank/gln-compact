import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.AlgebraicForms

namespace AbsoluteGrothendieck.WeakMarkings.U.W72
open AbsoluteGrothendieck.L0 (EmbeddingStatement)
open AbsoluteGrothendieck.WeakMarkings.U.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepsExist_of_embeddings_of_transports (hE : GaussFieldDataExistence p) (hM : EmbeddingStatement p) (hP : TransportsAndPairsExist p) : StepsExist p :=
  Sex.stepsExist_of_hypotheses_holds p hE hM hP

end AbsoluteGrothendieck.WeakMarkings.U.W72
