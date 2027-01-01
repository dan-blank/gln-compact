import GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Hybrid.GeneralBoxes

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve.Hybrid

open NumberField Finset Filter Automorphic.Fourth.Large
open GaussianFoundations.Statement.Hecke (arch norm_arch)
open Units.dirichletUnitTheorem (w₀)
open Real (exp log)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {𝔞 : Ideal (𝓞 F)}

def row (ψ : Hecke F) (τ : ℝ) (𝔫 : Ideal (𝓞 F)) : ℂ := twistedChar ψ τ 𝔫 * √(ψ.𝔪.absNorm / totient ψ.𝔪)

structure Chart (K Z : ℝ) (e : InfinitePlace F → ℤ) (t : Finset (Ideal (𝓞 F))) where
  x : Ideal (𝓞 F) → InfinitePlace F → ℝ
  M : Label F → Ideal (𝓞 F) → ℂ
  small : ∀ 𝔫 ∈ t, ∀ w ≠ w₀, |x 𝔫 w| ≤ K
  first : ∀ 𝔫 ∈ t, |x 𝔫 w₀| ≤ K * Z
  eq (ψ : Hecke F) (τ : ℝ) : ψ.n = e → ∃ z, ‖z‖ ≤ 1 ∧ ∀ 𝔫 ∈ t, row ψ τ 𝔫 = M (label ψ) 𝔫 * cis (∑ w, (ψ.t w - τ) * x 𝔫 w) * z
  whole : ∀ Q ≥ 1, Bessel (labels F Q) t M (K * (Z + Q ^ 2))
  cell : ∀ Q ≥ 1, ∀ T : InfinitePlace F → ℝ, (∀ w, 1 ≤ T w) → ∀ u ⊆ t, ∀ 𝔪 ∈ u, (∀ 𝔫 ∈ u, ∀ w, T w * |x 𝔫 w - x 𝔪 w| ≤ 1) →
    Bessel (labels F Q) u M (K * (Z / ∏ w, T w + Q ^ 2))

variable [IsTotallyReal F]

end SteinbergRankThree.Analysis.Sieve.Hybrid
