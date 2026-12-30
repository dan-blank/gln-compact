module
public import AbcConjecture.NumberFields.ThetaHeights.Statements.FaltingsHeight
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsHeight.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open NumberField Module IsDedekindDomain MvPolynomial

variable {g M : ℕ}

def ThetaFunctionNonzero : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ c : Characteristic g M, ∃ z : Fin g → ℂ, thetaFunction M τ z c ≠ 0

end AbcNumberFields.ThetaHeights
