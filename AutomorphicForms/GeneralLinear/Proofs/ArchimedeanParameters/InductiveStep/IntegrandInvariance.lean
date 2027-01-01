import AutomorphicForms.GeneralLinear.ArchimedeanParameters.CutoffKernel
import AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Main
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.IntegrandComparison
import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergBase.Fubini

open Filter Complex Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.LastRowIntegrationFormula

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem hM : ReductionTheory.St_mat := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main

theorem uni_up (h : m ≤ n) (u : GL (Fin m) 𝕜) (hu : Uni u) : Uni (up h u) :=
  ((hM 𝕜 n).z0 _).2.1.2 (((hM 𝕜 n).up m h u).2.2.1 0 (((hM 𝕜 m).z0 _).2.1.1 hu))

end GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable
