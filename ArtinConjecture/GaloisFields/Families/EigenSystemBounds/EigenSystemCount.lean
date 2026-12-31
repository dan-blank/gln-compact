import ArtinConjecture.GaloisFields.Statements.FamilyComplexes.FiniteLevelAndLimit
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ComplexRankBound
open ArtinGalois.Fam

section lin
variable {L : Type} [Field L]

def Bd {r : ℕ → ℕ} (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) L) : ∀ i, Submodule L (Fin (r i) → L)
  | 0 => ⊥
  | i + 1 => LinearMap.range (d i).mulVecLin

variable {T : Type} {r : ℕ → ℕ} (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) L) (i : ℕ)
  (A : T → Matrix (Fin (r i)) (Fin (r i)) L)

end lin
end ArtinGaloisProofs.ComplexRankBound
