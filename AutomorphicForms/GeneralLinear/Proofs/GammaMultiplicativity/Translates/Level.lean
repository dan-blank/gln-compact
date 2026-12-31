import AutomorphicForms.GeneralLinear.GammaMultiplicativity.FinitePlaceLemmas
import AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InverseTranspose.LocalInvolution
import AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Translates.UniformLevel

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.TranslatesLocalWhittaker
open GeneralLinearForms.Proofs₂.InvolutionLocalWhittaker (localMatrixSize_mul_le₂)

theorem main : AdelicAnalysis.St_cmp → AdelicAnalysis.St_bas → ReductionTheory.St_mat → TranslatesPreserveLocalWhittaker := by
  intro hcmp hbas _ k _ _ u n c t w μ ht
  refine ⟨fun hW y g hy => ?_, fun hM => ?_, fun hS => ?_⟩
  · unfold act Finsupp.sum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    show μ x * w (y * g * x) = _ * (μ x * w (g * x))
    rw [mul_assoc y g x, hW y _ hy]; ring
  · obtain ⟨C, r, hC⟩ := hM
    refine ⟨∑ x ∈ μ.support, ‖μ x‖ * (|C| * localMatrixSize u x ^ r), r, fun g => ?_⟩
    unfold act Finsupp.sum
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h0 : 0 ≤ localMatrixSize u (g * x) := le_trans zero_le_one (GeneralLinearForms.Proofs₂.InvolutionLocalWhittaker.one_le_localMatrixSize u _)
    calc ‖w (g * x)‖ ≤ C * localMatrixSize u (g * x) ^ r := hC _
      _ ≤ |C| * localMatrixSize u (g * x) ^ r := by gcongr; exact le_abs_self C
      _ ≤ |C| * (localMatrixSize u g * localMatrixSize u x) ^ r := by gcongr; exact localMatrixSize_mul_le₂ hbas u g x
      _ = |C| * localMatrixSize u x ^ r * localMatrixSize u g ^ r := by rw [mul_pow]; ring
  · obtain ⟨t', h1, h2, h3⟩ := GeneralLinearForms.Proofs₂.TranslatesUniformLevel.level hbas hcmp u t ht μ
    exact ⟨t', h1, h2, h3 w hS⟩

end GeneralLinearForms.Proofs₂.TranslatesLocalWhittaker
