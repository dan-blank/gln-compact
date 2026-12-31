import Mathlib
import AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.CharacterRank

noncomputable section

namespace PadicSections
namespace G
namespace CharactersAndValuations

open Classical Finset
open scoped TensorProduct commutatorElement

abbrev kb : Type := AlgebraicClosure Z2

def BaseChangedMatrix {M : Type} [AddCommGroup M] [Module Z2 M] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : M →ₗ[Z2] Matrix ι ι Z2) (μ : kb ⊗[Z2] M) : Matrix ι ι kb :=
  (matrixEquivTensor ι Z2 kb).symm (LinearMap.baseChange kb A μ)

def CharacterMatrixMapProperty (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) (w₀ : AlgebraicClosurePlace) (C : ℕ)
    (A : HHp W S w₀ →ₗ[Z2] Matrix (RealPlacesOf S) (RealPlacesOf S) Z2) : Prop :=
  ∃ (S' : Finset AlgebraicClosurePlace) (B₁ : Submodule Z2 (W → Z2)) (η : HHp W S w₀ →ₗ[Z2] B₁ →ₗ[Z2] (W → Z2)),
    S ⊆ S' ∧ B₁ ≤ H1 W S ∧ IsOrbitRepresentativeSet W S' ∧ #S' ≤ #S + C ∧
    Module.finrank Z2 (H1 W S) ≤ Module.finrank Z2 B₁ + C ∧
    ∀ (z : HHp W S w₀) (β : B₁), (∀ v ∈ S', v.Fn → ¬ v.T2 → ∀ g : D W v, (β : W → Z2) g = 0) ∧
      IsLocallyConstant (η z β) ∧ FactorsThroughUnramifiedOff W S' (η z β) ∧
      dd (η z β) = cup (z : (W → Z2) × (AlgebraicClosurePlace → Z2)).1 β ∧
      (∀ w ∈ PS S, ∀ g : D W w, η z β g = (z : (W → Z2) × (AlgebraicClosurePlace → Z2)).2 w * (β : W → Z2) g) ∧
      sg W S (η z β) = (A z).mulVec (sg W S β)

def ForallBoundedRankSetting (B₀ : ℕ) (X : Subgroup (HE.GK ℚ) → Finset AlgebraicClosurePlace → AlgebraicClosurePlace → Prop) : Prop :=
  ∀ W S w₀, TwoAdicTraceWeights.IsOpenContainingConjugations W → IsOrbitRepresentativeSet W S → w₀ ∈ PS S → BB W S ≤ B₀ → X W S w₀

def O0 : Prop := (∀ B₀, ∃ C, ForallBoundedRankSetting B₀ fun W S w₀ => ∃ A, CharacterMatrixMapProperty W S w₀ C A) ∧
  ∀ B₀ C, ∃ C', ForallBoundedRankSetting B₀ fun W S w₀ => ∀ A A', CharacterMatrixMapProperty W S w₀ C A → CharacterMatrixMapProperty W S w₀ C A' →
    ∀ μ, (BaseChangedMatrix A μ - BaseChangedMatrix A' μ).rank ≤ C'

def CharacterKernelSubgroup₃ (W : Subgroup (HE.GK ℚ)) (π : W → Z2) : Subgroup (HE.GK ℚ) :=
  Subgroup.closure {g | ∃ h : g ∈ W, π ⟨g, h⟩ = 0}

def IsAuxiliaryQuadraticStep (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) (π : W → Z2) (Λ : Finset AlgebraicClosurePlace) (ι : W) : Prop :=
  π ∈ ModTwoCharacters W ∧ (∀ v ∈ Λ, v.Fn ∧ ¬ v.T2) ∧ IsOrbitRepresentativeSet W (S ∪ Λ) ∧ Disjoint S Λ ∧ π ∈ H1 W (S ∪ Λ) ∧
    sg W S π = 0 ∧ (∀ v ∈ S, v.Fn → (∀ g ∈ InertiaSet₂ W v, π g = 0) ∧ ∃ g : D W v, π g ≠ 0) ∧
    (∀ v ∈ Λ, ∃ g ∈ InertiaSet₂ W v, π g ≠ 0) ∧ (∃ v ∈ Λ, ∃ g ∈ InertiaSet₂ W v, (g : W) = ι) ∧ π ι = 1 ∧
    rho (CharacterKernelSubgroup₃ W π) ≤ rho W

def SU (S : Finset AlgebraicClosurePlace) (ι : HE.GK ℚ) (S₁ : Finset AlgebraicClosurePlace) : Prop :=
  ∀ v, v ∈ S₁ ↔ v ∈ S ∨ ∃ c c' : {c : HE.GK ℚ // TwoAdicTraceWeights.IsComplexConjugation₇ c}, (Sum.inr c : AlgebraicClosurePlace) ∈ S ∧
    v = (Sum.inr c' : AlgebraicClosurePlace) ∧ c'.1 = ι⁻¹ * c.1 * ι

def dg (W : Subgroup (HE.GK ℚ)) : AlgebraicClosurePlace → ℕ
  | .inl u => ((D W (Sum.inl u)).map W.subtype).relIndex (ValuationStabilizer u.1)
  | .inr _ => 1

def RestrictFirstCoordinate (W W' : Subgroup (HE.GK ℚ)) : ((W → Z2) × (AlgebraicClosurePlace → Z2)) →ₗ[Z2] ((W' → Z2) × (AlgebraicClosurePlace → Z2)) :=
  (LinearMap.funLeft Z2 Z2 fun g : W' => if h : g.1 ∈ W then (⟨g.1, h⟩ : W) else 1).prodMap LinearMap.id

def Up : Prop := ∀ B₀ C, ∃ C', ForallBoundedRankSetting B₀ fun W S w₀ => ∀ π Λ ι, IsAuxiliaryQuadraticStep W S π Λ ι → ∀ S₁, SU S ι.1 S₁ →
  TwoAdicTraceWeights.IsOpenContainingConjugations (CharacterKernelSubgroup₃ W π) ∧ IsOrbitRepresentativeSet (CharacterKernelSubgroup₃ W π) S₁ ∧ (∀ w ∈ PS S, dg (CharacterKernelSubgroup₃ W π) w = 2 * dg W w) ∧
  ∃ (h : ∀ z ∈ VanishingClassPairs W S w₀, RestrictFirstCoordinate W (CharacterKernelSubgroup₃ W π) z ∈ VanishingClassPairs (CharacterKernelSubgroup₃ W π) S₁ w₀)
    (h' : ∀ z ∈ HHp W S w₀, RestrictFirstCoordinate W (CharacterKernelSubgroup₃ W π) z ∈ HHp (CharacterKernelSubgroup₃ W π) S₁ w₀),
    Function.Injective ((RestrictFirstCoordinate W (CharacterKernelSubgroup₃ W π)).restrict h) ∧
    ∀ A A', CharacterMatrixMapProperty W S w₀ C A → CharacterMatrixMapProperty (CharacterKernelSubgroup₃ W π) S₁ w₀ C A' →
      ∀ μ, o (BaseChangedMatrix A μ) ≤ o (BaseChangedMatrix A' (LinearMap.baseChange kb ((RestrictFirstCoordinate W (CharacterKernelSubgroup₃ W π)).restrict h') μ)) + C'

instance Subgroup_normal_instance (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) : (UnramifiedOffOrbitsKernel W S).Normal :=
  Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun h => h.1

end CharactersAndValuations
end G
end PadicSections
