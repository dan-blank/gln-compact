import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ErrorEulerProduct.LFunctionProperties
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ErrorEulerProduct.PhaseComparison

noncomputable section
namespace AutomorphicGLn.Converse.Error
open AutomorphicGLn.Statement Complex ComplexConjugate Filter Topology Metric MeasureTheory AutomorphicGLn.Input.Continuation

variable {k : Type} [Field k] [NumberField k] {η H c B : ℝ} {U : Set ℝ} {a : Power k → ℂ} {L : ℂ → ℂ} {s : ℂ} {φ : ℝ → ℂ}

variable (k) in
def zeta₀ : ℝ := ∑' n : Power k, Real.exp (-(9 / 8) * deg n)

variable [IsImaginaryQuadratic k]

theorem IsGood.tail (h : IsGood η H c U a L) (hη : 0 < η) (hs : 7 / 4 ≤ s.re) (x : ℝ) :
    ‖∑' n, term a s n - partialSum a x s‖ ≤ c * Real.exp (-x / 8) * zeta₀ k := by
  have := h.nonneg
  rw [← (h.summable hη (by linarith)).sum_add_tsum_compl (s := upTo k x), partialSum, add_sub_cancel_left, _root_.tsum_subtype]
  refine tsum_of_norm_bounded ((summable_deg k (by norm_num)).hasSum.mul_left _) fun n => ?_
  by_cases m : deg n ≤ x
  · rw [Set.indicator_of_notMem (by simpa using m), norm_zero]; positivity
  grw [norm_indicator_le_norm_self, h.norm_term_le hη, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [deg_pos n])) this

end AutomorphicGLn.Converse.Error
