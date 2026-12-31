import GaussianModel.LanglandsGroup.AutomorphicForms.Defs
import GaussianModel.LanglandsGroup.Models.Defs

namespace LanglandsGroupTheory.Statement
open GaussianFoundations

def EquippedExists : Prop := ∃ (L : Lin) (_ : World L), Integers.Large L ∧ Nonempty (Integers.Theta L) ∧ Equipped L

end LanglandsGroupTheory.Statement
