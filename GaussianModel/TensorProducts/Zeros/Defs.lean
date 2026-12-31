import GaussianModel.TensorProducts.Statement

noncomputable section
namespace GaussianTensorProducts
open FormsOfAllRanks.Statement Filter Real Finset ComplexConjugate
open scoped ContDiff ArithmeticFunction.vonMangoldt

def place (p : ℕ) : Statement.Primes := Rat.HeightOneSpectrum.primesEquiv.symm (if h : p.Prime then ⟨p, h⟩ else ⟨2, Nat.prime_two⟩)

def traces {I : Type} [Fintype I] {n : I → ℕ} (f : ∀ i, Eigenform (n i) ℚ) (p : ℕ) : ℂ := ∏ i, ∑ j, (f i).α (place p) j

namespace Zeros

def oscillatingProfile (y θ σ : ℝ) : ℝ := (3 + cos (y * σ + θ)) / 4

def crossing (b : ℕ → ℂ) (φ ψ : ℝ → ℝ) (α β : ℝ) : ℂ := ∑' m : ℕ, b m * ((√m)⁻¹ * ∫ σ, φ (σ - α) * ψ (σ - log m - β) : ℝ)

structure Datum (q : ℕ) where
  d : ℕ
  (dense sparse : ℕ → ℂ)
  dense_roots (z : ℂ) : ∑ i ∈ range d, dense i * z ^ i = 0 → ‖z‖ = √q ∨ ‖z‖ = (√q)⁻¹
  sparse_roots (z : ℂ) : ∑ i ∈ range d, sparse i * z ^ i = 0 → ‖z‖ = √q ∨ ‖z‖ = (√q)⁻¹
  χ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  ne_zero : χ ≠ 0

def Datum.Small {q : ℕ} (D : Datum q) (a : ℕ → ℂ) (M t y θ θ' : ℝ) : Prop :=
  ∃ b : ℕ → ℂ, (∀ m, ‖b m‖ ≤ M * Λ m) ∧ (∀ p : ℕ, p.Prime → exp (t / 2) ≤ p → b p = a p * log p) ∧
    ‖∑ i ∈ range D.d, ∑ j ∈ range D.d, D.dense i * D.sparse j * crossing b (D.χ * oscillatingProfile y θ) (D.χ * oscillatingProfile y θ') (t + i * log q) (j * log q)‖ ≤ M

def Sharp (a : ℕ → ℂ) (q : ℕ) : Prop := ∃ D : Datum q, ∀ ε > 0, ∀ᶠ t in atTop, ∀ y θ θ', |y| ≤ exp t → D.Small a (exp (ε * t)) t y θ θ'

def Holds (E : (ℕ → ℂ) → ℕ → Prop) : Prop := ∀ (I : Type) [Fintype I] [Nonempty I] (n : I → ℕ) (f : ∀ i, Eigenform (n i) ℚ), (∀ i, 2 ≤ n i) →
  ∃ a, (a = traces f ∨ a = conj (traces f)) ∧ {q : ℕ | q.Prime ∧ E a q}.Nontrivial

def Geometry : Prop := Holds Sharp

@[fun_prop] theorem contDiff_oscillation {k} (y θ) : ContDiff ℝ k (oscillatingProfile y θ) := by unfold oscillatingProfile; fun_prop

@[fun_prop] theorem continuous_oscillatingProfile (y θ) : Continuous (oscillatingProfile y θ) := by unfold oscillatingProfile; fun_prop

end GaussianTensorProducts.Zeros
