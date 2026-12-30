import AbelianVarieties.MumfordTate.ThetaModels.Main
import AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateForms.RationalUniform

open Abc.ThetaFunction Abc.ComplexTorus Abc.Galois Abc.AbelianVariety Abc.AbelianVariety.Torus
open Matrix Complex AlgebraicGeometry

namespace MumfordTateTateForms

open Bridge

def TateRationalUniform : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (e : AlgebraicClosure ℚ →+* ℂ) (A : Variety K) (g : ℕ), varietyDimension A = g →
    (∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : (Fin g → ℂ) →+ ComplexPoints A e),
      IsExponential t u) ∧
    ∀ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : (Fin g → ℂ) →+ ComplexPoints A e),
      IsExponential t u →
      Nonempty (Module.Basis (Fin (g + g)) ℤ u.ker) ∧
      ∀ b : Module.Basis (Fin (g + g)) ℤ u.ker,
        (∀ (l : ℕ) [Fact l.Prime] (σ : ℂ ≃+* ℂ) (h : ∀ z ∈ K, σ (e z) = e z),
          ∃! R, IsTateMatrix u (fun i => (b i : Fin g → ℂ)) l (conjugation A h) R) ∧
        ∀ k : ℕ, ∃ (W : Submodule ℚ ((Fin (2 * k) → Fin (g + g)) → ℚ)) (F₀ : IntermediateField ℚ ℂ),
          FiniteDimensional ℚ F₀ ∧ ∀ (l : ℕ) [Fact l.Prime],
          (padicSpan W l : Set _) = TateForms u (fun i => (b i : Fin g → ℂ))
            (G := fun σ => ∀ z ∈ K, σ (e z) = e z) (fun _ h => conjugation A h) l k ∧
          (padicSpan W l : Set ((Fin (2 * k) → Fin (g + g)) → ℚ_[l])) =
            {w | ∀ (σ : ℂ ≃+* ℂ) (h : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ F₀, σ z = z) →
              ∀ R, IsTateMatrix u (fun i => (b i : Fin g → ℂ)) l (conjugation A h) R →
                FormFixed (R.map (↑))
                  (((cyclotomicCharacter ℂ l σ : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) w}

end MumfordTateTateForms
