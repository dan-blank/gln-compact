import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Calculus.Deriv.Star

namespace FormsAsCovers.Summit.Tempered.Coef

open Filter Topology Set Real
open Complex (I)
open scoped ComplexConjugate

variable {f g a b a' b' J A B M p q : ℂ → ℂ}

def Has (f a b : ℂ → ℂ) : Prop := ∀ s v : ℂ, HasDerivAt (fun t : ℝ => f (s + t * v)) (v * a s + conj v * b s) 0

namespace Has
variable (h : Has f a b)
include h

theorem congr (e : ∀ s, g s = f s ∧ a' s = a s ∧ b' s = b s) : Has g a' b' := by simpa only [Has, e] using h

theorem mul (k : Has g a' b') : Has (f * g) (a * g + f * a') (b * g + f * b') := fun s v => ((h s v).fun_mul (k s v)).congr_deriv (by simp; ring)

end Has

end FormsAsCovers.Summit.Tempered.Coef
