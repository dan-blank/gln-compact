import GaussianModel.RankTwo.Automorphic.AnalyticStatements.Defs
import GaussianModel.RankTwo.Automorphic.Covers.Defs

noncomputable section

namespace SteinbergRankThree.Analysis

open NumberField Filter Topology Finset ComplexConjugate MeasureTheory
open Complex (I)

export Automorphic (ideals primes euler archSize IsChar Weil)
export GaussianFoundations.Ideles (Place pnorm)
export GaussianFoundations.Statement (Hecke)

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}

def sym₃ (α : Fin 3 → ℂ) (k : ℕ) : ℂ := ∑ j ∈ range (k + 1), Automorphic.sym (α 0) (α 1) j * α 2 ^ (k - j)

def poly (Z : ℝ) (c : Ideal (𝓞 F) → ℂ) (ψ : Hecke F) (t : ℝ) : ℂ := ∑ 𝔫 ∈ ideals F Z, c 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + t * I)

def mass (Z : ℝ) (c : Ideal (𝓞 F) → ℂ) : ℝ := ∑ 𝔫 ∈ ideals F Z, ‖c 𝔫‖ ^ 2 / 𝔫.absNorm

def HasMean {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Place F → V) (m : V) : Prop :=
  Tendsto (fun x => (Real.log x)⁻¹ • ∑ v ∈ primes F x, (Real.log (pnorm v) / pnorm v) • g v) atTop (𝓝 m)

def cond (ψ : Hecke F) : ℝ := ψ.𝔪.absNorm * archSize ψ 0

structure InFamily (S : Finset (Place F)) (B Q : ℝ) (ψ : Hecke F) : Prop where
  primitive : ψ.Primitive
  le : ψ.𝔪.absNorm ≤ Q
  ge : Q ≤ B * ψ.𝔪.absNorm
  coprime : ∀ v ∈ S, ¬v.asIdeal ∣ ψ.𝔪
  even : ψ.n = 0
  first : ψ.t Units.dirichletUnitTheorem.w₀ = 0
  frequency (w) : |ψ.t w| ≤ B

open Classical in
def chars (S : Finset (Place F)) (B Q : ℝ) : Finset (Hecke F) := if h : {ψ | InFamily S B Q ψ}.Finite then h.toFinset else ∅

theorem inFamily_of_mem {B Q ψ} (h : ψ ∈ chars S B Q) : InFamily S B Q ψ := by
  unfold chars at h; split at h <;> simp_all

def IsUnitary (α : Fin 3 → ℂ) : Prop := ‖∏ i, α i‖ = 1 ∧ conj (∑ i, α i) = ∑ i, (α i)⁻¹

structure Series (S : Finset (Place F)) where
  α : Place F → Fin 3 → ℂ
  zero : ∀ v ∈ S, α v = 0
  unitary : ∀ v ∉ S, IsUnitary (α v)
  le : ∃ A : ℕ, ∀ v i, ‖α v i‖ ≤ (pnorm v : ℝ) ^ A
  L : Hecke F → ℂ → ℂ
  holomorphic {ψ : Hecke F} : ψ.Primitive → DifferentiableOn ℂ (L ψ) {s | 0 < s.re}
  hasSum : ∃ σ : ℝ, ∀ ψ : Hecke F, ψ.Primitive → ∀ s : ℂ, σ < s.re →
    HasSum (fun 𝔫 => euler (fun v => sym₃ (α v)) 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ s) (L ψ s)
  bound : ∃ A : ℕ, ∀ ψ : Hecke F, ψ.Primitive → ∀ s : ℂ, 1 / 2 ≤ s.re → ‖L ψ s‖ ≤ (cond ψ * (2 + |s.im|)) ^ A
  ε : Hecke F → Circle
  κ : Hecke F → ℝ
  γ : Hecke F → ℝ → Circle
  equation {ψ : Hecke F} (t : ℝ) : ψ.Primitive → L ψ (1 / 2 + t * I) = (ε ψ * Circle.exp (-(κ ψ * t)) * γ ψ t : Circle) * conj (L ψ (1 / 2 + t * I))
  κ_le : ∀ δ > (0 : ℝ), ∃ C, ∀ ψ : Hecke F, ψ.Primitive → κ ψ ≤ (3 + δ) * Real.log (cond ψ) + C
  κ_near (B) : ∀ δ > (0 : ℝ), ∀ᶠ Q in atTop, ∀ ψ, InFamily S B Q ψ → |κ ψ - 3 * Real.log Q| ≤ δ * Real.log Q
  lipschitz : ∀ δ > (0 : ℝ), ∃ C, ∀ ψ : Hecke F, ψ.Primitive → ∀ t u,
    ‖(γ ψ t - γ ψ u : ℂ)‖ ≤ (δ * Real.log (archSize ψ 0) + C * (1 + |t| + |u|)) * |t - u|
  equicontinuous (B) : ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ Q ψ φ, InFamily S B Q ψ → InFamily S B Q φ → (∀ w, |ψ.t w - φ.t w| ≤ δ) →
    (∀ v ∈ S, ‖ψ.χ v.asIdeal - φ.χ v.asIdeal‖ ≤ δ) → ∀ t, |t| ≤ B → ‖(γ ψ t - γ φ t : ℂ)‖ ≤ η

namespace Series

variable (A A' : Series S)

def coeff : Ideal (𝓞 F) → ℂ := euler fun v => sym₃ (A.α v)

def trace (v : Place F) : ℂ := ∑ i, A.α v i

def log (Z : ℝ) (ψ : Hecke F) (t : ℝ) : ℂ := ∑ v ∈ primes F Z, ∑ k ∈ Icc 1 ⌊Z⌋₊ with (pnorm v : ℝ) ^ k ≤ Z,
  (∑ i, A.α v i ^ k) / k * (ψ.χ v.asIdeal / (pnorm v : ℂ) ^ (1 / 2 + t * I)) ^ k

structure IsCover : Prop where
  tempered : ∀ v ∉ S, ∀ i, ‖A.α v i‖ = 1
  mean : HasMean (‖A.trace ·‖ ^ 2) 1
  riemann {ψ : Hecke F} {s : ℂ} : ψ.Primitive → 0 < s.re → A.L ψ s = 0 → s.re = 1 / 2
  positive : ∃ C : ℝ, ∀ ψ : Hecke F, ψ.Primitive → ∀ s : ℂ, 1 / 2 < s.re → -C * Real.log (cond ψ * (2 + |s.im|)) ≤ (logDeriv (A.L ψ) s).re

def Near {S' : Finset (Place F)} (A' : Series S') : Prop := HasMean (fun v => ‖A.trace v - A'.trace v‖ ^ 2) 0

def phase (Z : ℝ) (ψ : Hecke F) (t : ℝ) : Circle := A.ε ψ * Circle.exp (-(A.κ ψ * t)) * A.γ ψ t * Circle.exp (-(2 * (A.log Z ψ t).im))

end Series

variable (F)

class HasSieve : Prop where
  finite (S : Finset (Place F)) (B Q) : {ψ | InFamily S B Q ψ}.Finite
  sieve (B) : ∃ C : ℝ, ∀ (S : Finset (Place F)), ∀ Q ≥ (1 : ℝ), ∀ c t, ∑ ψ ∈ chars S B Q, ‖poly (Q ^ 2) c ψ t‖ ^ 2 ≤ C * Q ^ 2 * mass (Q ^ 2) c

class HasSecond : Prop where
  out {S : Finset (Place F)} (A : Series S) (B) : ∃ (C : ℝ) (N : ℕ), ∀ Q ≥ (1 : ℝ), ∀ T : ℝ,
    ∑ ψ ∈ chars S B Q, ∫ t in T..T + 1, ‖A.L ψ (1 / 2 + t * I)‖ ^ 2 ≤ C * (1 + |T|) ^ N * Q ^ 2 * mass (Q ^ 2) A.coeff

class HasRankin : Prop where
  mass_le {S : Finset (Place F)} (A : Series S) : ∀ δ > (0 : ℝ), ∀ᶠ Z in atTop, mass Z A.coeff ≤ Real.log Z ^ (1 + δ)
  generic {S S' : Finset (Place F)} {A : Series S} {A' : Series S'} (v i) : A'.IsCover → A.Near A' → ‖A.α v i‖ ^ 2 < pnorm v
  primes_le {S : Finset (Place F)} (A : Series S) : ∀ δ > (0 : ℝ), ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ P : Finset (Place F),
    s * ∑ v ∈ P, Real.log (pnorm v) * ‖A.trace v‖ ^ 2 / ((pnorm v : ℝ) ^ (1 + s) + ‖A.trace v‖ ^ 2) ≤ 1 + δ

end SteinbergRankThree.Analysis
