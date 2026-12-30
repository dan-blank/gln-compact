module
public import AbcConjecture.NumberFields.ThetaHeights.Statements.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix MvPolynomial

variable {g : ℕ}

def siegelActionDenom (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def siegelAction (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
    (siegelActionDenom γ τ)⁻¹

def CongruentOne {ι : Type} [DecidableEq ι] (n : ℕ) (γ : Matrix ι ι ℤ) : Prop :=
  ∀ i j, (n : ℤ) ∣ (γ - 1) i j

def NullProportional (M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ thetaConstant M τ' = κ • thetaConstant M τ

end AbcNumberFields.ThetaHeights
