import GaussianModel.Foundations.Statement.Towers
import GaussianModel.Foundations.Motives.FlagAutomorphisms
import GaussianModel.Foundations.LargeExtensions.Defs

namespace GaussianFoundations.Motives
open Filter Topology Set Galois Integers

class PrimeWeights : Prop where
  out : ∃ C > 0, ∀ (a b : ℝ) (s : Finset Nat.Primes), a ≤ b → (∀ p : Nat.Primes, Real.log p ∈ Ioo a b → p ∈ s) →
    (∀ p ∈ s, Real.log p ∈ Icc a b) → |∑ p ∈ s, Real.log p / p - (b - a)| ≤ C * Real.exp (-a / 4)

end GaussianFoundations.Motives
