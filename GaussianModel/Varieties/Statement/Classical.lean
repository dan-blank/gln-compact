import GaussianModel.Cohomology.Weil.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.FDeriv.Defs

namespace GaussianVarieties.Statement
open MvPolynomial

def Riemann (α : ℕ → Multiset ℂ) (N j r : ℕ) : Prop := ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | (j : ℝ) / 2 < s.re} ∧
  (∀ s : ℂ, (j : ℝ) / 2 < s.re → F s = 0 → s.re = (j + 1) / 2) ∧ ∀ s : ℂ, (j : ℝ) / 2 + 1 < s.re →
    HasProd (fun p : {p : ℕ // p.Prime ∧ N ≤ p} => ((α p).map fun a => (1 - a * (p.1 : ℂ) ^ (-s))⁻¹).prod) (F s / (s - (j / 2 + 1)) ^ r)

end GaussianVarieties.Statement
