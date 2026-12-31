import GaussianModel.RankTwo.Descent.Classes.Roofs
import GaussianModel.RankTwo.TameSystems.GeneralSubspaces.Submodularity

namespace SteinbergRankThree.Descent.Walls.Cut
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {V Y L R D M : Sys Ω} {N A N' A' B B' E E' K : Ω.Sub Unit} {j : ℕ} {η ε δ u s c Λ : ℝ}

def Traces (k : SubField Ω) (V : Sys Ω) (j : ℕ) (η u s : ℝ) (Y L : Sys Ω) : Prop := ∃ Q P E C, (k Q ∧ Q ≠ ⊥) ∧ (k P ∧ P ≠ ⊥) ∧
  (E.IsSub k (L * sys P ⊥) ∧ (L * sys P ⊥).size - Sys.size E ≤ u * (L * sys P ⊥).rank) ∧ Sys.IsCut k V j η C (Y * sys Q ⊥) ∧
    ((L * sys P ⊥).rank ≤ 2 * E.rank → s * (Y * sys Q ⊥).rank ≤ C.rank ∧ Sys.Covers k η C E)

variable [Complete Ω]

end SteinbergRankThree.Descent.Walls.Cut
