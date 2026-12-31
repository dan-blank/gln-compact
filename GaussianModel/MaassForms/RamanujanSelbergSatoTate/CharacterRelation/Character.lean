import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Maass.Further.Relation
open Finset Polynomial

variable {z : ℂ}

def character (m : ℕ) (z : ℂ) : ℂ := ∑ j ∈ range (m + 1), z ^ (m - 2 * j : ℤ)

end Maass.Further.Relation
