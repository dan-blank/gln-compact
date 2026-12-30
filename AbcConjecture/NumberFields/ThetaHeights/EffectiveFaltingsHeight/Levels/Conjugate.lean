module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ProportionalThetaConstants
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.Statement
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement
public import AbcConjecture.NumberFields.ThetaHeights.Torus.Statement
public import AbcConjecture.NumberFields.ThetaHeights.EffectiveFaltingsHeight.Levels.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.FaltingsHeightExplicit

open MvPolynomial Matrix

variable {g M : ℕ}

def ThetaFunctionCongruenceTransformationWith (K : ℕ → ℕ → ℕ) : Prop :=
  ∀ g N : ℕ, 2 ≤ N → 0 < K g N ∧ ∀ M : ℕ, 0 < M → K g N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CongruentOne (M * N) γ → ∃ ε : Characteristic g M → ℂ,
        (∀ c c', SameClass M N c c' → ε c = ε c') ∧
        ∀ τ, Siegel τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, thetaFunction M (siegelAction γ τ) (A *ᵥ z) c = h z * ε c * thetaFunction M τ z c

def ThetaFunctionCongruenceExplicit : Prop :=
  ThetaFunctionCongruenceTransformationWith fun _ N => 2 * N

end AbcNumberFields.ThetaHeights.FaltingsHeightExplicit
