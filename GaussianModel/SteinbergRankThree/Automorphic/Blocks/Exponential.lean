import GaussianModel.SteinbergRankThree.Automorphic.Defs
import GaussianModel.RankTwo.Automorphic.Ideals.EulerProducts
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Complex.TaylorSeries

noncomputable section

namespace SteinbergRankThree.Analysis.Blocks

open NumberField Finset Automorphic
open Complex (I)

section Local

variable {q r : ℕ → ℂ}

def expo (q : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => (∑ j ∈ range (k + 1), q (j + 1) * expo q (k - j)) / (k + 1)

@[simp] theorem expCoeff_zero₂ : expo q 0 = 1 := by rw [expo]
@[simp] theorem expCoeff_one₂ : expo q 1 = q 1 := by simp [expo]

end Local

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {Z : ℝ} {q r : Place F → ℕ → ℂ} {𝔫 : Ideal (𝓞 F)}

def term (ψ : Hecke F) (t : ℝ) : Ideal (𝓞 F) →*₀ ℂ where
  toFun 𝔫 := ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + t * I)
  map_zero' := by rw [map_zero, zero_div]
  map_one' := by rw [map_one, map_one]; simp
  map_mul' a b := by simp only [map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]; ring

variable (F) in
def powers (Z : ℝ) : Finset (Place F × ℕ) := {x ∈ primes F Z ×ˢ Icc 1 ⌊Z⌋₊ | (pnorm x.1 : ℝ) ^ x.2 ≤ Z}

def logSum (Z : ℝ) (q : Place F → ℕ → ℂ) (ψ : Hecke F) (t : ℝ) : ℂ := ∑ x ∈ powers F Z, q x.1 x.2 / x.2 * term ψ t x.1.asIdeal ^ x.2

def sums (A : Series S) (v : Place F) (k : ℕ) : ℂ := ∑ i, A.α v i ^ k

def coeffs (q : Place F → ℕ → ℂ) : Ideal (𝓞 F) → ℂ := euler fun v => expo (q v)

@[simp] theorem coeffs_top : coeffs q ⊤ = 1 := euler_top (by simp)
@[simp] theorem coeffs_prime (v : Place F) : coeffs q v.asIdeal = q v 1 := (euler_prime (by simp) v).trans expCoeff_one₂

end SteinbergRankThree.Analysis.Blocks
