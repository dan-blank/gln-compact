import Functoriality.SmallRank.GroupTheory.Adequacy.Defs
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q
namespace ColumnSubspaceUnipotents

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev AffineCoordIndex (ι : Type) := (ι ⊕ Fin 2) × (ι ⊕ Fin 2)

def isCol (ij : AffineCoordIndex ι) : Prop := ij.1.isLeft = true ∧ ij.2 = Sum.inr 0

instance : DecidablePred (isCol (ι := ι)) := fun _ => by unfold isCol; infer_instance

variable {K : Type} [Field K]

end ColumnSubspaceUnipotents
end AutomorphyLifting.Q
end
end
