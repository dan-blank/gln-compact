import AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CompactAverages.PowerInequality
import AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IwasawaDecomposition.InvertibleMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GindikinKarpelevichIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K}
  {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)} {n : ℕ}

theorem cont_up {m n : ℕ} (h : m ≤ n) : Continuous (up (R := K) h) := by
  unfold up
  apply Continuous.units_map
  show Continuous fun g : Matrix (Fin m) (Fin m) K => (1 + inc K n m * (g - 1) * (inc K n m)ᵀ : Matrix (Fin n) (Fin n) K)
  fun_prop

def ff (a : ℝ) (κ : GL (Fin n) K) : ℝ≥0∞ := ENNReal.ofReal (bt κ) ^ (-a)

theorem measurable_averagingIntegrand (hc : Continuous (bt : GL (Fin n) K → ℝ)) (a : ℝ) : Measurable (ff a : GL (Fin n) K → ℝ≥0∞) :=
  (ENNReal.measurable_ofReal.comp hc.measurable).pow_const _

end GeneralLinearForms.GodementJacquet.GindikinKarpelevichIntegral
