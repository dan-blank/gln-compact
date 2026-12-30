module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Conjugate
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.StabilizerOrbits

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix

def ThetaFunctionCongruenceTransformation : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CongruentOne (M * N) γ → ∃ ε : Characteristic g M → ℂ,
        (∀ c c', SameClass M N c c' → ε c = ε c') ∧
        ∀ τ, Siegel τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, thetaFunction M (siegelAction γ τ) (A *ᵥ z) c = h z * ε c * thetaFunction M τ z c

end AbcNumberFields.ThetaHeights
