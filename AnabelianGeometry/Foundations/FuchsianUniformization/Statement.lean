import Mathlib
noncomputable section
open UpperHalfPlane NumberField
open scoped MatrixGroups IntermediateField
namespace PadicSections.Fuchs
structure MeromorphicFunctionField₂ (M : Type) [Field M] [Algebra ℂ M] where
  R : Subalgebra ℂ (ℍ → ℂ)
  ι : R →ₐ[ℂ] M
  τ : R
  act : SL(2, ℝ) →* (M ≃ₐ[ℂ] M)
  d : Derivation ℂ M M
  hol : (∀ f, f ∈ R ↔ DifferentiableOn ℂ (f ∘ ofComplex) {z | 0 < z.im}) ∧ ∀ z : ℍ, τ.1 z = z
  fr : Function.Injective ι ∧ ∀ a : M, ∃ f g : R, g ≠ 0 ∧ a * ι g = ι f
  ac : ∀ (γ : SL(2, ℝ)) (f g : R), (∀ z : ℍ, g.1 (γ • z) = f.1 z) → act γ (ι f) = ι g
  de : ∀ f g : R, (∀ z : ℍ, HasDerivAt (f.1 ∘ ofComplex) (g.1 z) z) → d (ι f) = ι g
section D
variable {M : Type} [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M)
def MeromorphicFunctionField₂.K (Γ : Subgroup SL(2, ℝ)) : IntermediateField ℂ M := IntermediateField.fixedField (Γ.map X.act)
end D
def IsCocompactFuchsian (Γ : Subgroup SL(2, ℝ)) : Prop := (∀ C : Set ℍ, IsCompact C → {γ | γ ∈ Γ ∧ ∃ z ∈ C, γ • z ∈ C}.Finite) ∧
  ∃ C : Set ℍ, IsCompact C ∧ ∀ z : ℍ, ∃ γ ∈ Γ, γ • z ∈ C
def HasCentralStabilizer (Γ : Subgroup SL(2, ℝ)) (z : ℍ) : Prop := ∀ γ ∈ Γ, γ • z = z → γ = 1 ∨ γ = -1
def A3 : Prop := ∀ Γ, IsCocompactFuchsian Γ → Γ.FG ∧ (∀ Γ', Subgroup.Commensurable Γ' Γ → IsCocompactFuchsian Γ') ∧ ∀ g, IsCocompactFuchsian (Γ.map (MulAut.conj g).toMonoidHom)
end PadicSections.Fuchs
