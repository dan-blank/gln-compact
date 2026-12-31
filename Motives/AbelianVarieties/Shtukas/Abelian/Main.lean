import Motives.AbelianVarieties.Shtukas.Abelian.WeightOneOccurrence
import Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Main
import Motives.AbelianVarieties.Shtukas.Abelian.TateModules.Main
import Motives.AbelianVarieties.Shtukas.Gluing.Main
import Motives.AbelianVarieties.Shtukas.Main

namespace ShtukaTheory.Abelian

def Positivity : Prop :=
  ∀ m : ℕ → Positive.Motive, ∃ W : HeightedPlaceSystem, W.HasScaling ∧ Theta.Theorem W ∧ ∀ n, (m n).IsPositive W

variable (E : ∃ W : HeightedPlaceSystem, W.HasScaling) (P : Positivity) (K : AbelianVarietyHypotheses)
include E P K

end ShtukaTheory.Abelian
