module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.Statements
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.Defs
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.Torus

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial NumberField MeasureTheory

def ThetaFormsBound : Prop :=
  ∀ (g N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < N → 0 < k → Siegel τ →
    Module.finrank ℂ (Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (Characteristic g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (thetaFunctionVector N τ z) G}) ≤ (k * N ^ 2) ^ g

end AbcNumberFields.ThetaHeights
