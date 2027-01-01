import AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealInducedVectors.TranslationContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {n : ℕ}

theorem isOpen_U : IsOpen {x : Mx n ℝ | IsUnit (of x)} := by
  have : {x : Mx n ℝ | IsUnit (of x)} = {x | (of x).det ≠ 0} := by
    ext x; simp only [Set.mem_ofPred_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [this]
  have hc : Continuous fun x : Mx n ℝ => of x := continuous_id
  exact isOpen_ne_fun hc.matrix_det continuous_const

theorem cutoff_eq_zero_of_not_isUnit {β : Mx n ℝ → ℂ} (hβ : Cpt β) {x : Mx n ℝ} (hx : ¬ IsUnit (of x)) : β x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hβ.2.2 h)

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E']

instance fmc : IsFiniteMeasureOnCompacts (muM (volume : Measure ℝ) n n) := by
  unfold muM; infer_instance

end GeneralLinearForms.GodementJacquet.ConvolutionRealPlace
