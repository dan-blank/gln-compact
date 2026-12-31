import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.SmallOperators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace FormsAsCovers.Summit.Tempered.Mean

open Infinity Filter
open Capelli (Weights)
open Matrix (of)

variable {k : ℕ} {σ δ : ℝ} {μ : Bool → Fin (k + 2) → ℂ} {D : Module.End ℂ (Weights (k + 2))}

def Tied (s : ℂ) (t l : ℝ) : Prop := s = (t + 2 * l : ℝ) ∧ 0 ≤ t ∧ 0 ≤ l

variable (o : 0 ≤ σ) (pδ : 0 < δ) (room : 4 * σ + 4 * δ ≤ 1)
include o pδ room

end FormsAsCovers.Summit.Tempered.Mean
