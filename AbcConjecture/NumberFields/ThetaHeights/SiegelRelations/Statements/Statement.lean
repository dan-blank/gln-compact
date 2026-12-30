module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.ModularTransformation
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.BoundedIntegral.Density
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial Filter Topology

def FourierExpansion : Prop :=
  ∀ g M : ℕ, 0 < M → ∃ L : ℕ, 0 < L ∧
    ∃ Φ : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ →ₗ[ℂ] ((SiegelIndex g → ℤ) → ℂ),
      (∀ G T, Φ G T ≠ 0 → ∀ x : Fin g → ℝ, 0 ≤ ∑ p : SiegelIndex g, (T p : ℝ) * x p.1.1 * x p.1.2) ∧
      (∀ G (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
        HasSum (fun T : SiegelIndex g → ℤ =>
            Φ G T * exp (2 * Real.pi * I * (∑ p : SiegelIndex g, (T p : ℂ) * τ p.1.1 p.1.2) / L))
          (aeval (thetaFrameValue M τ) G)) ∧
      (∀ m T, IsAlgebraic ℚ (Φ (monomial m 1) T)) ∧
      ∀ G, (∀ τ, Siegel τ → aeval (thetaFrameValue M τ) G = 0) → Φ G = 0

def ThetaJacobianImage : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ h : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ,
      (∃ τ, Siegel τ ∧ eval (thetaFrameValue M τ) h ≠ 0) ∧
      ∀ x : Characteristic g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ,
          (∀ τ, Siegel τ → eval (thetaFrameValue M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, Siegel τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * thetaConstant M τ c)
            (fun f => s ^ frameDegree g * frameJacobian M τ f)

end AbcNumberFields.ThetaHeights
