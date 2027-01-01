import AutomorphicForms.GeneralLinear.GodementJacquet.RealPrincipalSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerFunctionalBaseCase
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {n : ℕ}

theorem lie_left (X : Matrix (Fin n) (Fin n) ℝ) (F : GL (Fin n) ℝ → ℂ) (x0 g : GL (Fin n) ℝ) :
    lie (MonoidHom.id _) X (fun g => F (x0 * g)) g = lie (MonoidHom.id _) X F (x0 * g) := by
  simp only [lie, mul_assoc]

theorem dE_comp_mul_left₂ (a b : Fin n) (F : GL (Fin n) ℝ → ℂ) (x0 g : GL (Fin n) ℝ) :
    elementaryLieDerivative (MonoidHom.id _) a b (fun g => F (x0 * g)) g = elementaryLieDerivative (MonoidHom.id _) a b F (x0 * g) := by
  simp only [elementaryLieDerivative, lie_left]

theorem wd_left (w : List (Fin n × Fin n)) (F : GL (Fin n) ℝ → ℂ) (x0 : GL (Fin n) ℝ) :
    wd w (fun g => F (x0 * g)) = fun g => wd w F (x0 * g) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    funext g
    show elementaryLieDerivative (MonoidHom.id _) p.1 p.2 (wd w (fun g => F (x0 * g))) g = elementaryLieDerivative (MonoidHom.id _) p.1 p.2 (wd w F) (x0 * g)
    rw [ih, dE_comp_mul_left₂]

end

end GeneralLinearForms.GodementJacquet.WhittakerFunctionalBaseCase
