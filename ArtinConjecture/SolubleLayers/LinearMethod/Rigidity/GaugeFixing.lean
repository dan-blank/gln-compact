import ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.RigidMatrices
import ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.LogarithmicDerivatives
import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.GaugeFixing
import ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.LinearAlgebra

namespace ArtinSoluble.L.GaugeRigidity
open Matrix Charts G Sum
open TwistRankBound (sl den)

set_option linter.unusedSectionVars false
variable {K P P' B Z σ : Type} [Field K] [CharZero K] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P'] [Fintype B] [DecidableEq B]
  [Fintype Z] [DecidableEq Z] [Fintype σ] (g : Matrix (B ⊕ Z) (B ⊕ Z) K) (π : P → B) (C : Matrix P P K)

def Rows : Prop := ∀ z₀ a a', (∀ z ≠ z₀, ∀ y ≠ z₀, g a (inr z) * g a' (inr y) = g a (inr y) * g a' (inr z)) → a = a'

structure Anchor : Prop where
  rigid : Rigid g.toBlocks₂₂
  isNotDiagonallySymmetrizable₂ : IsNotDiagonallySymmetrizable g.toBlocks₂₂
  rows : Rows g
  cols : Rows gᵀ

variable {g π C} {M N : Matrix (P ⊕ Z) (P ⊕ Z) K} {t : Z → K}

end ArtinSoluble.L.GaugeRigidity
