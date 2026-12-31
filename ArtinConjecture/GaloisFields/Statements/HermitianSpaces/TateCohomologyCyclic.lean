import ArtinConjecture.SolubleLayers.Lagrangians.LocalisationFormula
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.CyclicTateCohomology
open Finset TensorProduct
section Defs
variable {O A A' : Type} [CommRing O] [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O A']

def nm (n : ℕ) (σ : Module.End O A) : Module.End O A := ∑ i ∈ range n, σ ^ i
def Z0 (σ : Module.End O A) : Submodule O A := LinearMap.ker (σ - 1)
def B0 (n : ℕ) (σ : Module.End O A) : Submodule O A := LinearMap.range (nm n σ)
def NormKernel (n : ℕ) (σ : Module.End O A) : Submodule O A := LinearMap.ker (nm n σ)
def AugmentationImage (σ : Module.End O A) : Submodule O A := LinearMap.range (σ - 1)
def Bij (f : A →ₗ[O] A') (Z B : Submodule O A) (Z' B' : Submodule O A') : Prop :=
  (∀ x ∈ Z, f x ∈ Z') ∧ (∀ x ∈ Z, f x ∈ B' ↔ x ∈ B) ∧ ∀ y ∈ Z', ∃ x ∈ Z, y - f x ∈ B'
def TateBij (n : ℕ) (σ : Module.End O A) (σ' : Module.End O A') (f : A →ₗ[O] A') : Prop :=
  f ∘ₗ σ = σ' ∘ₗ f ∧ Bij f (Z0 σ) (B0 n σ) (Z0 σ') (B0 n σ') ∧ Bij f (NormKernel n σ) (AugmentationImage σ) (NormKernel n σ') (AugmentationImage σ')
def cupDegreeNegOne (n : ℕ) (σ : Module.End O A) (σ' : Module.End O A') (a : A) : A' →ₗ[O] A ⊗[O] A' :=
  ∑ j ∈ range n, ∑ i ∈ range j, TensorProduct.mk O A A' ((σ ^ i) a) ∘ₗ (σ' ^ j)

def EvenMark (n : ℕ) (σ : Module.End O A) (a : A) : Prop := a ∈ Z0 σ ∧
  ∀ (A' : Type) [AddCommGroup A'] [Module O A'] (σ' : Module.End O A'), σ' ^ n = 1 →
    TateBij n σ' (map σ σ') (TensorProduct.mk O A A' a)
def OddMark (n : ℕ) (σ : Module.End O A) (a : A) : Prop := a ∈ NormKernel n σ ∧
  ∀ (A' : Type) [AddCommGroup A'] [Module O A'] (σ' : Module.End O A'), σ' ^ n = 1 →
    Bij (TensorProduct.mk O A A' a) (Z0 σ') (B0 n σ') (NormKernel n (map σ σ')) (AugmentationImage (map σ σ')) ∧
    Bij (cupDegreeNegOne n σ σ' a) (NormKernel n σ') (AugmentationImage σ') (Z0 (map σ σ')) (B0 n (map σ σ'))
end Defs

section Sch
variable (O X : Type) [CommRing O] [TopologicalSpace X]
def IntegralSchwartzFunctions₂ : Submodule O (X → O) where
  carrier := {f | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' a b := ⟨a.1.add b.1, a.2.add b.2⟩
  smul_mem' c _ a := ⟨a.1.comp (c • ·), a.2.comp_left (g := (c • ·)) (smul_zero c)⟩
variable {X}
def IntegralSchwartzFunctions₂.act (s : X ≃ₜ X) : Module.End O (IntegralSchwartzFunctions₂ O X) :=
  (LinearMap.funLeft O O s.symm).restrict fun _ h => ⟨h.1.comp_continuous s.symm.continuous, h.2.comp_homeomorph s.symm⟩
end Sch

end ArtinGalois.CyclicTateCohomology
