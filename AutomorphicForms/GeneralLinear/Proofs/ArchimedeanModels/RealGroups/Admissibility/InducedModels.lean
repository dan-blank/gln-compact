import Mathlib
import AutomorphicForms.GeneralLinear.ArchimedeanModels.InvariantBumps
import AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.GroupIntegralHolomorphic

open Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityInducedModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (extendByZero_of_isUnit extendByZero_eq_zero_of_not_isUnit₂ continuous_of_smoothAt_id)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma IG_add_of_igc (μ : Measure 𝕜) {F F' : GL (Fin n) 𝕜 → ℂ} (h : IGc μ F) (h' : IGc μ F') : GeneralLinearIntegral μ (fun x => F x + F' x) = GeneralLinearIntegral μ F + GeneralLinearIntegral μ F' := by
  unfold GeneralLinearIntegral
  unfold IGc at h h'
  rw [← integral_add h h']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : IsUnit (of x)
  · simp only [extendByZero_of_isUnit _ hx]; ring
  · simp only [extendByZero_eq_zero_of_not_isUnit₂ _ hx]; simp

lemma groupIntegral_const_mul (μ : Measure 𝕜) (F : GL (Fin n) 𝕜 → ℂ) (c : ℂ) : GeneralLinearIntegral μ (fun x => c * F x) = c * GeneralLinearIntegral μ F := by
  unfold GeneralLinearIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : IsUnit (of x)
  · simp only [extendByZero_of_isUnit _ hx]; ring
  · simp only [extendByZero_eq_zero_of_not_isUnit₂ _ hx]; simp

end GeneralLinearForms.Proofs₂.AdmissibilityInducedModels
