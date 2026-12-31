import Mathlib
noncomputable section
open Classical Matrix Filter MvPolynomial
namespace PadicSections.G.HodgeTateEtaleChartDefinitions
section D
variable {K 𝓔 : Type} [NontriviallyNormedField K] [NormedField 𝓔] [NormedAlgebra K 𝓔] {d r : ℕ} {I : Type}
def IsDiscreteWithFrobeniusLift (A : Type) [NormedField A] (Q : ℕ) (p : ℝ) (V : A → A) : Prop := 0 < p ∧ p < 1 ∧ (∃ l f : ℕ, l.Prime ∧ 0 < f ∧ Q = l ^ f ∧ ‖(l : A)‖ < 1) ∧
  ∀ x : A, (‖x‖ < 1 → ‖x‖ ≤ p) ∧ ‖V x‖ = ‖x‖ ∧ (‖x‖ ≤ 1 → ‖V x - x ^ Q‖ < 1)
def IsFrobeniusDerivationField (Q : ℕ) (ϖ : K) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔) : Prop :=
  CompleteSpace 𝓔 ∧ IsUltrametricDist 𝓔 ∧ IsDiscreteWithFrobeniusLift 𝓔 Q ‖ϖ‖ V ∧ ∀ x, ‖U x‖ ≤ ‖x‖ ∧ (∀ m, U (V x * m) = x * U m) ∧ ∀ i, ‖δ i x‖ ≤ ‖x‖
def HasBoundedCoefficients₂ (f : MvPowerSeries (Fin d) K) : Prop := ∃ t : ℝ, ∀ n, ‖f n‖ ≤ t
def IsBoundedSeriesEmbedding (Q : ℕ) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔) (s : MvPowerSeries (Fin d) K → 𝓔) : Prop :=
  s 1 = 1 ∧ ∀ f g, HasBoundedCoefficients₂ f → HasBoundedCoefficients₂ g → s (f + g) = s f + s g ∧ s (f * g) = s f * s g ∧ (∀ c : K, s (c • f) = c • s f) ∧
    (∀ t : ℝ, ‖s f‖ ≤ t ↔ ∀ n, ‖f n‖ ≤ t) ∧ ((∀ n, g n = f (Q • n)) → U (s f) = s g ∧ ((∀ n, f n ≠ 0 → ∃ n', n = Q • n') → V (s g) = s f)) ∧
    ∀ i, (∀ n, g n = n i • f n) → δ i (s f) = s g
def Lr (Y : I → 𝓔) (ρ s t : ℝ) : Set 𝓔 :=
  closure {x | ∃ P : MvPolynomial I K, (∀ α, ‖P.coeff α‖ ≤ s ∧ ‖P.coeff α‖ * ρ ^ α.degree ≤ t) ∧ x = aeval Y P}
def HasUnitJacobian (δ : Fin d → Derivation K 𝓔 𝓔) (y : Fin d → 𝓔) : Prop := (∀ i, ‖y i‖ ≤ 1) ∧ ‖(of fun i j => δ i (y j)).det‖ = 1
def H1 (Q : ℕ) (ϖ : K) (V : 𝓔 → 𝓔) (Y : I → 𝓔) : Prop :=
  ∃ (C : ℕ), ∃ ρ₀ > (1 : ℝ), ∀ ρ > 1, ρ ≤ ρ₀ → ∀ i, V (Y i) - Y i ^ Q ∈ Lr (K := K) Y ρ ‖ϖ‖ (‖ϖ‖ * ρ ^ C)
variable {S : Type} [NormedAddCommGroup S] [NormedSpace K S]
def IsPolynomialGrowthFiltration {M : Type} [AddCommGroup M] [Module K M] (d : ℕ) (X : ℕ → Submodule K M) : Prop :=
  Monotone X ∧ ∃ C : ℕ, ∀ n, FiniteDimensional K (X n) ∧ Module.finrank K (X n) ≤ C * (n + 1) ^ d
def IsFilteredWithConnection (y : Fin d → 𝓔) (X : ℕ → Submodule K 𝓔) : Prop := IsPolynomialGrowthFiltration d X ∧ ∃ (c : ℕ) (J : 𝓔) (D : Fin d → 𝓔 →ₗ[K] 𝓔), J ≠ 0 ∧
  (∀ i (P : MvPolynomial (Fin d) K) m, D i (aeval y P * m) = aeval y (pderiv i P) * J * m + aeval y P * D i m) ∧
  ∀ n, ∀ m ∈ X n, J * m ∈ X (n + c) ∧ ∀ i, y i * m ∈ X (n + 1) ∧ D i m ∈ X (n + c)
end D
def E0 : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (d Q : ℕ) (ϖ : K), IsDiscreteWithFrobeniusLift K Q ‖ϖ‖ id →
  ∃ (𝓔 : Type) (_ : NormedField 𝓔) (_ : NormedAlgebra K 𝓔) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔) (s : _),
    IsFrobeniusDerivationField Q ϖ V U δ ∧ IsBoundedSeriesEmbedding Q V U δ s
def Lc : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d Q : ℕ) (ϖ : K) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔), IsFrobeniusDerivationField Q ϖ V U δ → ∀ (I : Type) [Finite I] (Y : I → 𝓔) (ρ s t : ℝ), (∀ i, ‖Y i‖ ≤ 1) → 1 < ρ →
  IsCompact (Lr (K := K) Y ρ s t) ∧ (∀ ρ' > ρ, ∀ ε > (0 : ℝ), ∃ T : Finset 𝓔, ∀ x ∈ Lr (K := K) Y ρ' s t, ∃ z ∈ T, x - z ∈ Lr (K := K) Y ρ ε ε) ∧
  ∀ x ∈ Lr (K := K) Y ρ s t, ‖x‖ ≤ s ∧ (∀ c : K, c • x ∈ Lr (K := K) Y ρ (‖c‖ * s) (‖c‖ * t)) ∧ ∀ s' t', ∀ x' ∈ Lr (K := K) Y ρ s' t',
    x - x' ∈ Lr (K := K) Y ρ (max s s') (max t t') ∧ x * x' ∈ Lr (K := K) Y ρ (s * s') (t * t')
end PadicSections.G.HodgeTateEtaleChartDefinitions
