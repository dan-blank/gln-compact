import AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries
import AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowIntegral
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentCoordinates

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankTwoWhittakerFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

abbrev T2 : Type := {p : Fin 2 × Fin 2 // p.1 < p.2}

theorem dd1 : dd ℝ = 1 := by unfold dd; exact Module.finrank_self ℝ

theorem sd_vol (μ : Measure ℝ) (h : IsSelfDualMeasure μ) : μ = volume := by
  obtain ⟨hμ, hG⟩ := h
  have e := Measure.isAddLeftInvariant_eq_smul μ (volume : Measure ℝ)
  have g : ∫ x : ℝ, Real.exp (-Real.pi * dd ℝ * ‖x‖ ^ 2) = 1 := by
    have := integral_gaussian Real.pi
    rw [div_self Real.pi_ne_zero, Real.sqrt_one] at this
    rw [← this]; congr 1; funext x; rw [dd1]; simp
  rw [e, integral_smul_nnreal_measure, g] at hG
  have hc : Measure.addHaarScalarFactor μ (volume : Measure ℝ) = 1 := by
    apply NNReal.coe_injective
    simpa [NNReal.smul_def] using hG
  rw [e, hc, one_smul]

instance : Unique T2 := ⟨⟨⟨(0, 1), by simp⟩⟩, fun ⟨⟨a, b⟩, h⟩ => by
  have h' : a.val < b.val := h
  have ha : a = 0 := Fin.ext (by simp; omega)
  have hb : b = 1 := Fin.ext (by simp; omega)
  subst ha hb; rfl⟩

def E : Matrix (Fin 2) (Fin 2) ℝ := single 0 1 1
def nn (y : ℝ) : GL (Fin 2) ℝ := nN fun _ => y

end GeneralLinearForms.Proofs₂.RankTwoWhittakerFormula
