import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers
import AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open Polynomial ProPGrothendieck.FinitelyGeneratedFields
def IsRootOfBoundedIntegralPolynomial (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) (y : ℕ) : Prop := ∃ f : ℤ[X], (∀ z : ℂ, aeval z f = 0 → ‖z‖ ^ 2 * y ≤ 1) ∧ aeval u f = 0
def Z1 : Prop := ∀ (K : Type) [Field K] [CharZero K], IsFinitelyGeneratedField K → ∃ F : Subfield K, FiniteDimensional F K ∧ IsFinitelyGeneratedField F ∧ ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω]
  [Algebra F Ω] [IsAlgClosure F Ω] (ψ : (Ω ≃ₐ[F] Ω) →* ℤ_[p]ˣ) (ι : algebraicClosure F Ω →+* PadicAlgCl p), p ≠ 2 → Continuous ψ →
  (∀ᶠ s : Ω ≃ₐ[F] Ω in nhds 1, IsInducedByPadicInertia F ι s → ψ s = 1) → ∀ s, ψ s ^ (p - 1) = 1
def LineCharacterEmbeddingsProperty : Prop := ForallFieldExtensions₂ fun K Ω _ _ _ => IsFinitelyGeneratedField K → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ I : Finset (algebraicClosure K Ω →+* PadicAlgCl p),
  ∀ (η : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ) (T : Finset (algebraicClosure K Ω)) (b : ℕ) (w : _ → ℕ), Continuous η →
  (∀ᶠ s : Ω ≃ₐ[K] Ω in nhds 1, ∀ (q : ℕ) [Fact q.Prime] (j : algebraicClosure K Ω →+* PadicAlgCl q) (n : ℕ), q ≠ p → (∀ c ∈ T, ‖j c‖ ≤ 1) →
    FinitelyGeneratedFields.Fr K j n s → IsRootOfBoundedIntegralPolynomial p (η s⁻¹) ((q ^ n) ^ b)) →
  (∀ ι ∈ I, ∀ᶠ s : Ω ≃ₐ[K] Ω in nhds 1, IsInducedByPadicInertia K ι s → η s = cyclotomicCharacter Ω p s.toRingEquiv ^ w ι) → ∃ ι ∈ I, b ≤ 2 * w ι
end ProPGrothendieck.FreeGroupTowers
