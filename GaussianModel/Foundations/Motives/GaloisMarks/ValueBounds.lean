import GaussianModel.Foundations.Motives.GaloisMarks.UniformErrorLevels

noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G]
  {w n : ℕ} {a b e d h H ℓ ξ ξ' ξ₀ P M x ε : ℝ} {X : L.Sub Unit} {v : L.Place} {ω : PrimePlace L} {p : Nat.Primes}

namespace Setup
variable (A : Setup D G)

def value (w : ℕ) (ξ ℓ H : ℝ) (X : L.Sub Unit) : ℝ := (𝔼 g, exc X (A.K w ξ ℓ H g)) / co G w ℓ H

structure IsGrid (d : ℝ) (n : ℕ) (τ : ℕ → ℝ) : Prop where
  pos : 0 < d
  mem (k : ℕ) : τ k ∈ Icc (-(2 * A.b) - d + k * d) (-(2 * A.b) + k * d)
  long : 4 * A.b ≤ n * d

variable {A}

variable [Averages L]

end Setup
end GaussianFoundations.Motives.Marks
