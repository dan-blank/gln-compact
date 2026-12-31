import Mathlib

noncomputable section
namespace MumfordTateTateForms.LG

def Free {p : ℕ} [Fact p.Prime] (x : ℂ_[p]) (s ρ : ℕ) : Prop :=
  ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ s → (∀ k, |P.coeff k| ≤ 2 ^ s) → ((p : ℝ) ^ ρ)⁻¹ ≤ ‖Polynomial.aeval x P‖
def Low {V : Type} (s : ℕ) (P : MvPolynomial V ℤ) : Prop := P.totalDegree ≤ s ∧ ∀ μ, |P.coeff μ| ≤ 2 ^ s
def ApproximatingTowers : Prop := ∀ (j B : ℕ) (V : Type) [Fintype V], ∀ᶠ κ : ℕ in Filter.atTop, ∀ F : MvPolynomial V ℤ, Low (κ ^ B) F →
  ∃ F' : MvPolynomial (V ⊕ Option V × Fin B) ℤ, Low (κ ^ 3) F' ∧ ∀ (A : Type) [CommRing A] (𝔪 : Ideal A) (w : V → A) (o : Option V × Fin B → A),
    (∀ v u, o (v, u) - v.elim 2 w ^ κ ^ (u + 1 : ℕ) ∈ 𝔪) → MvPolynomial.aeval (Sum.elim w o) F' - MvPolynomial.aeval w F ∈ 𝔪 ^ j
def EulerProductNewtonIdentity : Prop := ∀ (j : ℕ) (V : Type) (P : Polynomial (MvPolynomial V ℤ)), ∃ F : MvPolynomial (V ⊕ Bool) ℤ,
  ∀ (A : Type) [CommRing A] (𝔪 : Ideal A) (w : V → A) (a o o' : A), P.eval₂ (MvPolynomial.aeval w).toRingHom a ∈ 𝔪 ^ j → o - a ∈ 𝔪 →
    o' * P.derivative.eval₂ (MvPolynomial.aeval w).toRingHom a - 1 ∈ 𝔪 → MvPolynomial.aeval (Sum.elim w fun c => cond c o o') F - a ∈ 𝔪 ^ j
def DegreeOnePlacePrimes : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ c > (0 : ℝ), ∀ᶠ X : ℕ in Filter.atTop, ∃ Q ∈ Set.Icc X (X ^ 2),
  c * Q / Real.log Q ≤ Set.ncard {q ∈ Set.Icc Q (2 * Q) | q.Prime ∧ Nonempty (NumberField.RingOfIntegers K →+* ZMod q)}
def GaussPolycircleCoefficientBound : Prop := ∀ (p n : ℕ) [Fact p.Prime] (c : (Fin n →₀ ℕ) → ℂ_[p]) (w : ℂ_[p]) (M : ℝ), w ≠ 0 →
  (∀ x : Fin n → ℂ_[p], (∀ i, ‖x i‖ ≤ ‖w‖) → ∃ s, HasSum (fun d => c d * ∏ i, x i ^ d i) s ∧ ‖s‖ ≤ M) → ∀ d, ‖c d‖ * ‖w‖ ^ d.degree ≤ M

end MumfordTateTateForms.LG
