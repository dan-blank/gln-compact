import Reciprocity.RegularWeight.Statements.EndStatements.GlobalReciprocity
open DworkFamily.St
namespace RegularReciprocity.St
def ExistsNonDeRhamCharacter : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ ρ : LocalGaloisMatrixFunction p 1, IsContinuousRepOnOpenSubgroup ⊤ ρ ∧ ¬ IsDeRhamLocalRep ⊤ ρ
end RegularReciprocity.St
