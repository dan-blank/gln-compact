import AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Majorants
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Majorants.LeftCoordinateBounds
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.IwasawaIntegralFormula
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentGroup

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem modulus_pos_of_nonzero {t : 𝕜} (h : t ≠ 0) : 0 < md t := by
  unfold md; exact pow_pos (norm_pos_iff.mpr h) _

theorem norm_modulusPow_of_pos (t : 𝕜) (ht : 0 < md t) (s : ℂ) : ‖mp t s‖ = md t ^ s.re := by
  rw [mp, Complex.norm_exp, Real.rpow_def_of_pos ht]
  congr 1
  simp [mul_comm]

theorem modulus_mul_eq_mul (x y : 𝕜) : md (x * y) = md x * md y := by unfold md; rw [norm_mul, mul_pow]

theorem modulus_prod₅ (t : Fin n → 𝕜) : md (∏ i, t i) = ∏ i, md (t i) := by unfold md; rw [norm_prod, Finset.prod_pow]

theorem det_uni (y : GL (Fin n) 𝕜) (h : Uni y) : y.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun a b hab => by rw [h a b (le_of_lt hab)]; exact if_neg (ne_of_gt hab))]
  exact Finset.prod_eq_one fun i _ => by rw [h i i le_rfl, if_pos rfl]

end GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃
