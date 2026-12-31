import GaussianModel.SteinbergRankThree.ArithmeticGroup.Modulus
import GaussianModel.SteinbergRankThree.ArithmeticGroup.StrongApproximation
import GaussianModel.RankTwo.Automorphic.Vectors.Spectral.CompactOperators

noncomputable section

namespace SteinbergRankThree.Picard.Minors.Spectral

open Filter Topology Function MeasureTheory BoundedContinuousFunction
open scoped InnerProductSpace MatrixGroups Pointwise

variable [Datum] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : G → ℝ} (L : OpenSubgroup SL(3, ℚ_[ℓ]))

def lattice : Subgroup G := (L.1.comap Γ.toSL).map Γ.toG

def forms : Submodule ℂ (G →ᵇ ℂ) where
  carrier := {F | ∀ (γ : lattice L) g, F (γ * g) = F g}
  zero_mem' _ _ := rfl
  add_mem' a b γ g := congr($(a γ g) + $(b γ g))
  smul_mem' c _ a γ g := congr(c • $(a γ g))

theorem isClosed_forms : IsClosed (forms L : Set (G →ᵇ ℂ)) := by
  show IsClosed {F : G →ᵇ ℂ | ∀ (γ : lattice L) g, F (γ * g) = F g}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

instance : CompleteSpace (forms L) := (isClosed_forms L).completeSpace_coe

variable {L} (c : IsCompact (L : Set SL(3, ℚ_[ℓ])))
include c

end SteinbergRankThree.Picard.Minors.Spectral
