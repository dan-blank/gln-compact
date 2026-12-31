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
def IsLocalCharacterAt (χ : (FiniteAdeles₁₀ F)ˣ →* ℂˣ) (𝔭 : FinitePrime₆ F) (θ : Fˣ →* ℂˣ) : Prop := ∀ (c : Fˣ) (y : (FiniteAdeles₁₀ F)ˣ), (y : FiniteAdeles₁₀ F) = 1 + ev 𝔭 * algebraMap F _ ((c : F) - 1) → χ y = θ c
def IsIdealCharacterOf (N : ℕ) (χ : (FiniteAdeles₁₀ F)ˣ →* ℂˣ) (d : Ideal (𝓞 F) → ℂ) : Prop := ∀ (y : (FiniteAdeles₁₀ F)ˣ) 𝔫, (y : FiniteAdeles₁₀ F) - 1 ∈ ih (Ideal.span {(N : 𝓞 F)}) →
  (∀ z, z ∈ ih 𝔫 ↔ ∃ b ∈ IntegralFiniteAdeles₇ F, z = (y : FiniteAdeles₁₀ F) * b) → d 𝔫 = χ y
end A
def ForAllCuspFormModules (p : ∀ (F : Type) [Field F] [NumberField F] (V : HilbertQuasimodularForms.T F → ℤ) (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X], Au F V X → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] V (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] (A : Au F V X), IsTotallyReal F → p F V X A
def G0 : Prop := ForAllCuspFormModules fun F _ _ V X _ _ A => ∀ x, ((∀ y : (FiniteAdeles₁₀ F)ˣ, A.la (A.ρ (an y) x) = 0) → x = 0) ∧ ∀ (b : F) (z : FiniteAdeles₁₀ F), z ∈ IntegralFiniteAdeles₇ F →
  A.la (A.ρ (mk !![1, algebraMap F _ b + z; 0, 1]) x) = CompatibleSystemConstruction.ea (-b) * A.la x
def X1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : Finset (FinitePrime₆ F)) (θ : FinitePrime₆ F → Fˣ →* ℂˣ), (∀ 𝔭 ∈ T, IsSmoothCharacterAtPrime 𝔭 (θ 𝔭)) →
  ∃ N χ, IsRayCharacter₂ True N χ ∧ ∀ 𝔭 ∈ T, ∃ θ', IsLocalCharacterAt χ 𝔭 θ' ∧ ∀ u : Fˣ, od 𝔭 u = 0 → θ' u = θ 𝔭 u
def X2 : Prop := ∀ (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] [NumberField (Fx W')] (i : 𝓞 (Fx W) →+* 𝓞 (Fx W')), IsCyclicStep₂ W W' i → ∃ N η d, IsRayCharacter₂ True N η ∧ IsIdealCharacterOf N η d ∧ ∀ 𝔭' : Ideal (𝓞 (Fx W')), 𝔭'.IsMaximal →
  (N : 𝓞 (Fx W')) ∉ 𝔭' → Ideal.absNorm 𝔭' = Ideal.absNorm (𝔭'.comap i) ^ orderOf (d (𝔭'.comap i)) ∧ ¬ 𝔭' ^ 2 ∣ (𝔭'.comap i).map i
end PadicSections.G.CuspFormModules
