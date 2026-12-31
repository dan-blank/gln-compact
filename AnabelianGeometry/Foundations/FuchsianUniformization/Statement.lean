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
def MeromorphicFunctionField₂.HasMeromorphicValueAt (a : M) (z : ℍ) (c : ℂ) : Prop := ∃ f g : X.R, g.1 z ≠ 0 ∧ a * X.ι g = X.ι f ∧ f.1 z = c * g.1 z
def MeromorphicFunctionField₂.HasMeromorphicOrderAt (a : M) (z : ℍ) (n : ℤ) : Prop := ∃ c ≠ (0 : ℂ), X.HasMeromorphicValueAt (a / (X.ι X.τ - algebraMap ℂ M z) ^ n) z c
def MeromorphicFunctionField₂.K (Γ : Subgroup SL(2, ℝ)) : IntermediateField ℂ M := IntermediateField.fixedField (Γ.map X.act)
end D
def IsCocompactFuchsian (Γ : Subgroup SL(2, ℝ)) : Prop := (∀ C : Set ℍ, IsCompact C → {γ | γ ∈ Γ ∧ ∃ z ∈ C, γ • z ∈ C}.Finite) ∧
  ∃ C : Set ℍ, IsCompact C ∧ ∀ z : ℍ, ∃ γ ∈ Γ, γ • z ∈ C
def HasCentralStabilizer (Γ : Subgroup SL(2, ℝ)) (z : ℍ) : Prop := ∀ γ ∈ Γ, γ • z = z → γ = 1 ∨ γ = -1
def A0 : Prop := ∃ (M : Type) (_ : Field M) (_ : Algebra ℂ M), Nonempty (MeromorphicFunctionField₂ M)
def A3 : Prop := ∀ Γ, IsCocompactFuchsian Γ → Γ.FG ∧ (∀ Γ', Subgroup.Commensurable Γ' Γ → IsCocompactFuchsian Γ') ∧ ∀ g, IsCocompactFuchsian (Γ.map (MulAut.conj g).toMonoidHom)
def B1 : Prop := ∀ (M : Type) [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) Γ, IsCocompactFuchsian Γ → (∃ t : X.K Γ, Transcendental ℂ t ∧ FiniteDimensional ℂ⟮t⟯ (X.K Γ)) ∧
  ∃ P : ℍ → ValuationSubring (X.K Γ), (∀ z a, a ∈ P z ↔ ∃ c, X.HasMeromorphicValueAt a.1 z c) ∧ (∀ z z', P z = P z' ↔ ∃ γ ∈ Γ, γ • z = z') ∧
    (∀ V, V ∈ Set.range P ↔ V ≠ ⊤ ∧ ∀ c : ℂ, algebraMap ℂ (X.K Γ) c ∈ V) ∧ ∀ z, HasCentralStabilizer Γ z → ∃ a ∈ X.K Γ, X.HasMeromorphicOrderAt a z 1
def mt {L : Type} [Field L] (τ : L →+* ℝ) (b : 𝓞 L) (s : ℝ) (x : Fin 4 → 𝓞 L) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![τ (x 0) + τ (x 1) * s, τ b * (τ (x 2) + τ (x 3) * s); τ (x 2) - τ (x 3) * s, τ (x 0) - τ (x 1) * s]
end PadicSections.Fuchs
