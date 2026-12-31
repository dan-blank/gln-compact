import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.LimitCocycleStatement
import AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

open Matrix

namespace PadicSections
namespace B

abbrev AbsGaloisGroup (k : Type) [Field k] : Type := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k

def ActsAsResiduePower {A Ω : Type} [Field A] [NormedField Ω] (q : ℕ) (j : A →+* Ω) (σ : A → A) : Prop :=
  ∀ c : A, ‖j c‖ ≤ 1 → ‖j (σ c - c ^ q)‖ < 1

def InertiaElementsOver₂ (k : Type) [Field k] (T : Set ℕ) : Set (AbsGaloisGroup k) :=
  {σ | ∃ (p : ℕ) (_ : Fact p.Prime) (j : AlgebraicClosure k →+* PadicAlgCl p), p ∈ T ∧
    ActsAsResiduePower 1 j σ}

section Data
variable (k : Type) [Field k] (S : Finset ℕ) (F : Type) [Group F] [TopologicalSpace F]
  (α : AbsGaloisGroup k →* MulAut F) (c : ℕ → AbsGaloisGroup k → F)

def UnrStage : Prop := ∀ σ ∈ InertiaElementsOver₂ k {q | q ∉ S}, α σ = 1 ∧ ∀ i, c i σ = 1

def ContStage : Prop := ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) →
  IsOpen {γ : AbsGaloisGroup k | ∀ f, f⁻¹ * α γ f ∈ V} ∧ ∀ i, IsOpen {γ : AbsGaloisGroup k | c i γ ∈ V}

def SpecStage (Y : Type) (pt : ℕ → Y) : Prop :=
  ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure k →+* PadicAlgCl q) (σ : AbsGaloisGroup k),
    q ∉ S → ActsAsResiduePower q j σ → ∃ (R : Type) (_ : Finite R) (red : Y → R), ∀ i i',
      red (pt i) = red (pt i') → ∃ a, c i' σ = a⁻¹ * c i σ * α σ a

def KummerTwistedSectionsFinitelyManyPoints : Prop := ∀ G : Subgroup (AbsGaloisGroup k), IsOpen (G : Set (AbsGaloisGroup k)) → ∀ i,
  {i' | ∃ f, ∀ γ ∈ G, c i' γ = f⁻¹ * c i γ * α γ f}.Finite

end Data

end B
end PadicSections
