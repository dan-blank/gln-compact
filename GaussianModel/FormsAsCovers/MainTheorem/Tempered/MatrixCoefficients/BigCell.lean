import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Cylinder
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Coef

open Filter Topology Set Real MeasureTheory
open Complex (I)
open scoped ComplexConjugate

variable {d : ℝ} {N : ℕ} {G H A B : ℂ → ℂ × ℂ → ℂ} (ℓ : ℂ × ℂ →L[ℝ] ℝ)

def unitaryCharacter₂ (z : ℂ × ℂ) : ℂ := (ℓ z * I).exp

@[simp] theorem norm_unitaryCharacter (z) : ‖unitaryCharacter₂ ℓ z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[fun_prop] theorem continuous_unitaryCharacter : Continuous (unitaryCharacter₂ ℓ) := by unfold unitaryCharacter₂; fun_prop

end FormsAsCovers.Summit.Tempered.Coef
