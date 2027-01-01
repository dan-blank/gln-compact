import AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries
import AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Continuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n l : ℕ}

def ext (ξ : Fin l → ℝ) (b : Fin n) : ℝ := if h : b.val < l then ξ ⟨b, h⟩ else 0

theorem norm_mul_apply_le_of_norm_apply_le (P Q : Matrix (Fin n) (Fin n) ℝ) (p q : ℝ) (hq : 0 ≤ p) (hP : ∀ a b, ‖P a b‖ ≤ p) (hQ : ∀ a b, ‖Q a b‖ ≤ q) (a b : Fin n) :
    ‖(P * Q) a b‖ ≤ n * (p * q) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ c, ‖P a c * Q c b‖ ≤ ∑ _c : Fin n, p * q := Finset.sum_le_sum fun c _ => by
        rw [norm_mul]; exact mul_le_mul (hP a c) (hQ c b) (norm_nonneg _) hq
    _ = n * (p * q) := by simp

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates
