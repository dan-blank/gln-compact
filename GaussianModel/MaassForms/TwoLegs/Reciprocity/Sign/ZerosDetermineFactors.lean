import GaussianModel.Foundations.Motives.Conductors.FunctionalEquationRigidity
import GaussianModel.Foundations.Zeros.RiemannZeta.Hadamard

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Sign
open GaussianFoundations Complex Filter Topology Set MeasureTheory GaussianFoundations.Zeros GaussianFoundations.Zeros.LFun GaussianFoundations.Zeros.Zeta
open GaussianFoundations.Motives.Conductors (Completes logLocalFactorProduct ae_zero_of_real)
variable {a b w : ℝ → ℂ} {d : ℝ} {s c : ℂ} {r r' : ℕ} {f g Λ Λ' : ℂ → ℂ}

structure Completed (a : ℝ → ℂ) (r : ℕ) (Λ : ℂ → ℂ) : Prop extends Completes a r Λ where
  order : IsEntireOfOrderOne Λ
  riemann (s : ℂ) : Λ s = 0 → s.re = 1 / 2

open Classical in
def polar (ξ : ℝ) : ℂ := if ξ ∈ range fun n : ℕ => Real.log n then 0 else (1 - Real.exp (-2 * ξ) : ℝ) * (1 + exp (1 * ξ))

@[simp] theorem polar_log (n : ℕ) : polar (Real.log n) = 0 := by simp [polar]

end Maass.Legs.ReciprocityClassField.Sign
