import GaussianModel.Arakelov.Statement.Heights
import Mathlib.Analysis.Analytic.Order

namespace Arakelov.Statement
open MvPolynomial GaussianVarieties GaussianVarieties.Statement

def Eigenvalues (X : Factor) (N : ℕ) (α : ℕ → ℕ → Multiset ℂ) : Prop := ∀ p ≥ N, p.Prime → (∀ j, ∀ a ∈ α j p, ‖a‖ ^ 2 = p ^ j) ∧
  ∀ (K : Type) [Field K] [Finite K] (m : ℕ), Nat.card K = p ^ m →
    ((X.points K).ncard : ℂ) = ∑ j ∈ .range (2 * X.d + 1), (-1) ^ j * ((α j p).map (· ^ m)).sum

def Continues (α : ℕ → Multiset ℂ) (N j : ℕ) (F : ℂ → ℂ) : Prop := DifferentiableOn ℂ F {s | (j : ℝ) / 2 < s.re} ∧ F (j / 2 + 1) ≠ 0 ∧
  ∃ m : ℕ, ∀ s : ℂ, (j : ℝ) / 2 + 1 < s.re →
    HasProd (fun p : {p : ℕ // p.Prime ∧ N ≤ p} => ((α p).map fun a => (1 - a * (p.1 : ℂ) ^ (-s))⁻¹).prod) (F s / (s - (j / 2 + 1)) ^ m)

end Arakelov.Statement
