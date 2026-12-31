import Functoriality.SmallRank.GroupTheory.LarsenPink.RegularNilpotentJordanForm
import Functoriality.SmallRank.GaloisRepresentations.Adequacy.CocyclesModuloScalars
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q

section Vocab
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] {K : Type} [Field K]

def Unip (u : Matrix ι ι K) : Prop := IsNilpotent (u - 1)
def unipotentLog₃ (u : Matrix ι ι K) : Matrix ι ι K :=
  ∑ j ∈ Finset.range (Fintype.card ι), ((-1 : K) ^ j / ((j : K) + 1)) • (u - 1) ^ (j + 1)
def expN (x : Matrix ι ι K) : Matrix ι ι K :=
  ∑ j ∈ Finset.range (Fintype.card ι), ((j.factorial : K)⁻¹) • x ^ j
end Vocab

end AutomorphyLifting.Q
