import Motives.AbelianVarieties.Model.ModelExistence
import Motives.AbelianVarieties.BaseExistence.Main

namespace AbelianMotives
open ShtukaTheory

theorem modelExists : ModelExists := modelExists_of_comparison base_exists

def AbelianVarieties : Prop :=
  Abelian.AbelianVarietyHypotheses → Abelian.TheoremB 2 ∧ Abelian.RationalSystemQuaternionicRealization ∧ Abelian.NewformOccurs ∧ Abelian.NewformQuaternion

end AbelianMotives
