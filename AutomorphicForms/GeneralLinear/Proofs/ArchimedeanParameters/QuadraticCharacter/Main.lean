import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.Sign

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.ParameterGodementJacquet

theorem norm_dirichletPlaceValue_le_one {k : Type} [Field k] [NumberField k] {m : ℕ} (χ : DirichletCharacter ℂ m) (v : Pl k) : ‖DeepCharacters.dc χ v‖ ≤ 1 := by
  unfold DeepCharacters.dc; exact (norm_dirichletCharacter_inv_le_one χ _).1
theorem norm_inv_dirichletPlaceValue_le_one {k : Type} [Field k] [NumberField k] {m : ℕ} (χ : DirichletCharacter ℂ m) (v : Pl k) : ‖(DeepCharacters.dc χ v)⁻¹‖ ≤ 1 := by
  unfold DeepCharacters.dc; exact (norm_dirichletCharacter_inv_le_one χ _).2

end GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter
