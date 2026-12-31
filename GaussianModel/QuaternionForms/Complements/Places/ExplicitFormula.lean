import GaussianModel.QuaternionForms.Cone.ExplicitFormula.Formula
import GaussianModel.Foundations.Zeros.EulerProduct.Main

noncomputable section
namespace QuaternionForms.Text.Places
open GaussianFoundations Zeros Set MeasureTheory Cone ComplexConjugate
open Complex (I)
open scoped ContDiff
variable {Z : Flow} {κ : Measure Z} {S : Spectrum Z} {χ : Z → ℂ} {φ : ℝ → ℝ}

variable (Z) in
structure Test where
  n : ℕ
  c : Fin n → ℂ
  φ : Fin n → ℝ → ℝ
  χ : Fin n → Z → ℂ
  smooth (i) : ContDiff ℝ ∞ (φ i)
  compact (i) : HasCompactSupport (φ i)
  irr (i) : χ i ∈ Irr Z

def Test.f (T : Test Z) (z : Z) : ℂ := ∑ i, T.φ i (Z.pos z) * (T.c i * T.χ i z)

def Test.poles (T : Test Z) : ℂ := ∑ i, (∫ ξ, T.φ i ξ * (1 + Real.exp ξ) : ℝ) * (T.c i * ∫ g, T.χ i g ∂haar Z)

theorem Test.continuous (T : Test Z) : Continuous T.f := continuous_finsetSum _ fun i _ =>
  have := (T.smooth i).continuous; have := Irr.continuous (T.irr i); by fun_prop

end QuaternionForms.Text.Places
