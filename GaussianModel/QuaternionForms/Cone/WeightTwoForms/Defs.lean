import GaussianModel.Foundations.Statement.Representations

namespace QuaternionForms.Cone
open Complex Filter GaussianFoundations.SlidingFunctions

structure WeightTwo (a : ℕ → ℂ) (N : ℕ) : Prop where
  pos : 0 < N
  completed : ∃ (Λ : ℂ → ℂ) (ε B : ℂ) (c : ℝ), Differentiable ℂ Λ ∧ (∀ s, Λ s = ε * Λ (2 - s)) ∧ ∀ s : ℂ, c < s.re →
    HasProd (fun q : Nat.Primes => (1 - a q * (q : ℂ) ^ (-s) + if q.1 ∣ N then 0 else (q : ℂ) ^ (1 - 2 * s))⁻¹) (Λ s / (exp (B * s) * Gamma s))

end QuaternionForms.Cone
