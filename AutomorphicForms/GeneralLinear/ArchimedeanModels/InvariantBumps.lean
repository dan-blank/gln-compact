import AutomorphicForms.GeneralLinear.ArchimedeanModels.BumpOperatorLinearity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def InvariantBumpExists : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (U : Set (GL (Fin n) 𝕜)), IsOpen U → (1 : GL (Fin n) 𝕜) ∈ U → ∃ β : Mx n 𝕜 → ℝ, IsSymmetricBumpKernel β ∧ (∀ (o x : GL (Fin n) 𝕜), IsUnitaryGL o → β (o * x * o⁻¹).val = β x.val) ∧ ∀ x : GL (Fin n) 𝕜, β x.val ≠ 0 → x ∈ U
end GeneralLinearForms.ArchimedeanModels
