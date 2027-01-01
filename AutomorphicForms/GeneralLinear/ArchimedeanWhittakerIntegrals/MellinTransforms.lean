import AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation

open Filter Complex Matrix MeasureTheory Set Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet

def IsEntireGaussianDecay (E : ℂ → ℂ) : Prop := Differentiable ℂ E ∧ ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ C * Real.exp (-s.im ^ 2 / 2)

def MellinEntireBoundedInStrips : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ k : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → ∀ i : ℤ,
  IsEntireBoundedInStrips fun s => UnitsMellinTransform μ k (i, s)
def OneWeightMellinInversion : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∃ c : ℂ, c ≠ 0 ∧ ∀ (i : ℤ) (f : 𝕜ˣ → ℂ) (σ : ℝ),
  Continuous f → (∀ u t : 𝕜ˣ, ‖u.val‖ = 1 → f (u * t) = ch (i, 0) u * f t) → IUc μ (fun t => f t / ch (i, σ) t) →
  Integrable (fun y : ℝ => UnitsMellinTransform μ f (i, σ + y * I)) → ∀ t, c * f t = ∫ y : ℝ, UnitsMellinTransform μ f (i, σ + y * I) * ch (i, σ + y * I) t

def PhragmenLindelofStrip₂ : Prop := ∀ (E : ℂ → ℂ) (a b M : ℝ), IsEntireBoundedInStrips E → a ≤ b → (∀ s : ℂ, s.re = a ∨ s.re = b → ‖E s‖ ≤ M) → ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ M
def St_lim : Prop := ∀ (E : ℕ → ℂ → ℂ) (σ₀ : ℝ), (∀ m, IsEntireBoundedInStrips (E m)) →
  (∀ σ : ℝ, σ₀ < |σ| → ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ m' ≥ N, ∀ y : ℝ, ‖E m (σ + y * I) - E m' (σ + y * I)‖ ≤ ε) →
  ∃ E', IsEntireBoundedInStrips E' ∧ ∀ a b : ℝ, TendstoUniformlyOn E E' atTop {s | a ≤ s.re ∧ s.re ≤ b}
def St_per : Prop := ∀ (p : ℂ → ℂ) (C θ : ℝ), Differentiable ℂ p → (∀ s, p (s + 1) = p s) → θ < 2 * Real.pi → (∀ s : ℂ, ‖p s‖ ≤ C * Real.exp (θ * |s.im|)) → ∀ s, p s = p 0
def GammaQuotientPolynomialGrowth : Prop := ∀ (a b : ℂ) (σ₁ σ₂ : ℝ), ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → 1 + |a.im| ≤ |s.im| → ‖Gamma (1 - s - a) * (Gamma (s + b))⁻¹‖ ≤ C * |s.im| ^ N
def LiouvilleTypeTheorem : Prop := ∀ (g : ℂ → ℂ) (A B : Multiset ℂ) (c : ℂ) (τ σ₁ C : ℝ) (N : ℕ), Differentiable ℂ g → 0 < τ → A.card = B.card → 0 < A.card →
  (∀ s, g s * (A.map fun a => s + a).prod * (B.map fun b => s + b).prod = c * g (s + τ)) →
  (∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₁ + τ → ‖g s‖ ≤ C * (1 + |s.im|) ^ N) → ∀ s, g s = 0
end GeneralLinearForms.ArchimedeanWhittakerIntegrals
