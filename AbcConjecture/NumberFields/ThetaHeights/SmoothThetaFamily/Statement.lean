module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix MvPolynomial

def SiegelActionSiegel : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → Siegel τ →
      (siegelActionDenom γ τ).det ≠ 0 ∧ Siegel (siegelAction γ τ)

def SiegelActionMul : Prop :=
  ∀ (g : ℕ) (γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → δ ∈ symplecticGroup (Fin g) ℤ → Siegel τ →
      siegelAction (γ * δ) τ = siegelAction γ (siegelAction δ τ) ∧
        siegelAction (-γ) τ = siegelAction γ τ

def SiegelFixedFiniteOrder : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → Siegel τ → siegelAction γ τ = τ →
      ∃ k : ℕ, 0 < k ∧ γ ^ k = 1

def FiniteOrderCongruentOne : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (γ : Matrix ι ι ℤ) (n k : ℕ), 3 ≤ n → 0 < k →
    γ ^ k = 1 → CongruentOne n γ → γ = 1

end AbcNumberFields.ThetaHeights
