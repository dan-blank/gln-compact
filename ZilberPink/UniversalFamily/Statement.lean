import Mathlib
import ZilberPink.Siegel.Statement

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1
open Matrix Complex SiegelZilberPink
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g n r : ℕ}

abbrev UPt (g n : ℕ) := Pt g × (Fin g → ℂ) × (Fin n → ℂ)
def univ (g n : ℕ) : Set (UPt g n) := {p | p.1 ∈ siegel g ∧ ∀ j, p.2.2 j ≠ 0}
def per (τ : Pt g) (v : Fin g ⊕ Fin g → ℝ) : Fin g → ℂ := fromCols (1 : Pt g) (-τ) *ᵥ fun i => (v i : ℂ)
def spanOver (K : Type) [Field K] {ι : Type} (B : Set (ι → ℚ)) : Submodule K (ι → K) :=
  Submodule.span K ((fun b i => (b i : K)) '' B)

def mixed (g r : ℕ) : Set (Pt (g + r)) :=
  {T | T.IsSymm ∧ T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ siegel g}
def low (R : Type) [Zero R] [One R] (g : ℕ) (j : Fin r) : Fin (g + r) ⊕ Fin (g + r) → R :=
  Pi.single (.inl (Fin.natAdd g j)) 1
def InP (γ : Sp (g + r)) : Prop := ∀ j, γ.1 *ᵥ low ℤ g j = low ℤ g j
def corner (g : ℕ) (S : Pt r) : Pt (g + r) := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)

end HypothesesPart1
