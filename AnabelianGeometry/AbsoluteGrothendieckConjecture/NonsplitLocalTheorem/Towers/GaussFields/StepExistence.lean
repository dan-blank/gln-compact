import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.AlgebraicForms

namespace AbsoluteGrothendieck.CrossedProductExtension.W72
open AbsoluteGrothendieck.CrossedProductExtension.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepsExist_of_embeddings_of_transports₂ (hE : GaussPointExistence₃ p) (hM : EmbeddingStatement p) (hP : TransportsAndPairsExist p) : StepsExist p :=
  Sex.step_exists_main p hE hM hP

end AbsoluteGrothendieck.CrossedProductExtension.W72
