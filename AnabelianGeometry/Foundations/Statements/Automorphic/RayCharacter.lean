import Mathlib
import AnabelianGeometry.Foundations.Statements.Automorphic.GroupData
noncomputable section
open Classical NumberField Matrix
namespace PadicSections.G.CuspFormModules
open RealQuadraticModularity (Fx Qb)
open QuaternionEmbeddingHasseTheta (FiniteAdeles₁₀ IntegralFiniteAdeles₇ up ih IsCyclicStep₂ IsBaseChangeOfHeckeRoots)
open CompatibleSystemConstruction (FinitePrime₆ od)
section A
variable {F : Type} [Field F] [NumberField F]
def IsRayCharacter₂ (s : Prop) (N : ℕ) (χ : (FiniteAdeles₁₀ F)ˣ →* ℂˣ) : Prop := N ≠ 0 ∧ ∀ y : (FiniteAdeles₁₀ F)ˣ, ((∃ c : F, (s ∨ HilbertQuasimodularForms.IsTotallyPositiveElement c) ∧ (y : FiniteAdeles₁₀ F) = algebraMap F _ c) ∨
  ((y : FiniteAdeles₁₀ F) - 1 ∈ ih (Ideal.span {(N : 𝓞 F)}) ∧ ((y⁻¹ : (FiniteAdeles₁₀ F)ˣ) : FiniteAdeles₁₀ F) ∈ IntegralFiniteAdeles₇ F)) → χ y = 1
end A
end PadicSections.G.CuspFormModules
