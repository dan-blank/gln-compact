module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

def thetaBicone (g M : ℕ) : Set (Characteristic g M ⊕ Characteristic g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ (z : Fin g → ℂ) (s r : ℂ),
    x = Sum.elim (s • thetaVector M τ) (r • fun c => thetaFunction M τ z c)}

def thetaBiconeIdeal (g M : ℕ) : Ideal (MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) :=
  vanishingIdeal ℂ (thetaBicone g M)

def ThetaFunctionSmooth : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : SiegelIndex g → ℂ, ‖t‖ < ε → Siegel (siegelChart τ t)) ∧
    ∀ c : Characteristic g M,
      ContDiffOn ℂ 1 (fun p : (SiegelIndex g → ℂ) × (Fin g → ℂ) =>
        thetaFunction M (siegelChart τ p.1) p.2 c) (Metric.ball 0 ε ×ˢ Set.univ)

end AbcNumberFields.ThetaHeights
