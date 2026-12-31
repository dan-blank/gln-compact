import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part07
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TensorFunctionFields

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def TensorDifferentialAuxiliaryA : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂),
  (∃! c : TensorFunctionField C₁ C₂ →+ TensorFunctionField C₁ C₂, ∀ (x : C₁.F) (x' : C₂.F),
    c (x ⊗ₜ[Ω] x') = Δ₁.CartierOperator p x ⊗ₜ[Ω] Δ₂.CartierOperator p x') ∧
  ∀ σ : Ω ≃ₐ[K] Ω, ∃! c : TensorFunctionField C₁ C₂ →+ TensorFunctionField C₁ C₂, ∀ (x : C₁.F) (x' : C₂.F),
    c (x ⊗ₜ[Ω] x') = (C₁.lift σ).σ x ⊗ₜ[Ω] (C₂.lift σ).σ x'

end PadicSections.G.Mv
