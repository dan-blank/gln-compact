import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.PullbackDualMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.BirigidifiedMultiplicationPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.MumfordBundleSymmetric
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.BirigidifiedTorsionFree
namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_nonempty_pullback_pullbackSymmetry_iso_of_pullback_oneProdNsmul_iso_mumfordBundle


noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation"

namespace Symmetry
section Monoidal
variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

def swapMiddle (X₁ X₂ Y₁ Y₂ : C) : (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ≅ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂) :=
  calc (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ≅ X₁ ⊗ (X₂ ⊗ (Y₁ ⊗ Y₂)) := α_ _ _ _
    _ ≅ X₁ ⊗ ((X₂ ⊗ Y₁) ⊗ Y₂) := whiskerLeftIso _ (α_ _ _ _).symm
    _ ≅ X₁ ⊗ ((Y₁ ⊗ X₂) ⊗ Y₂) := whiskerLeftIso _ (whiskerRightIso (β_ _ _) _)
    _ ≅ X₁ ⊗ (Y₁ ⊗ (X₂ ⊗ Y₂)) := whiskerLeftIso _ (α_ _ _ _)
    _ ≅ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂) := (α_ _ _ _).symm

def isoOfInv {X P Q : C} (eP : X ⊗ P ≅ 𝟙_ C) (eQ : X ⊗ Q ≅ 𝟙_ C) : P ≅ Q :=
  calc P ≅ P ⊗ 𝟙_ C := (ρ_ _).symm
    _ ≅ P ⊗ (X ⊗ Q) := whiskerLeftIso _ eQ.symm
    _ ≅ (P ⊗ X) ⊗ Q := (α_ _ _ _).symm
    _ ≅ (X ⊗ P) ⊗ Q := whiskerRightIso (β_ _ _) _
    _ ≅ 𝟙_ C ⊗ Q := whiskerRightIso eP _
    _ ≅ Q := λ_ _

def isoOfTensorDual {X Y D : C} (e : X ⊗ D ≅ 𝟙_ C) (eY : Y ⊗ D ≅ 𝟙_ C) : X ≅ Y :=
  isoOfInv ((β_ _ _) ≪≫ e) ((β_ _ _) ≪≫ eY)

end Monoidal

section Rigid
variable {X Y : Scheme.{0}}

theorem rigid_tensor {P Q : Y.Modules} (g : X ⟶ Y)
    (hP : Nonempty ((Scheme.Modules.pullback g).obj P ≅ 𝟙_ _)) (hQ : Nonempty ((Scheme.Modules.pullback g).obj Q ≅ 𝟙_ _)) :
    Nonempty ((Scheme.Modules.pullback g).obj (P ⊗ Q) ≅ 𝟙_ _) := by
  obtain ⟨eP⟩ := hP; obtain ⟨eQ⟩ := hQ
  exact ⟨Scheme.Modules.pullbackTensorObjIso g P Q ≪≫ (eP ⊗ᵢ eQ) ≪≫ λ_ _⟩

theorem rigid_dual {P : Y.Modules} (hPinv : Scheme.Modules.IsInvertible P) (g : X ⟶ Y)
    (hP : Nonempty ((Scheme.Modules.pullback g).obj P ≅ 𝟙_ _)) :
    Nonempty ((Scheme.Modules.pullback g).obj (Scheme.Modules.dual P) ≅ 𝟙_ _) := by
  obtain ⟨eP⟩ := hP
  obtain ⟨e1⟩ := hPinv.pullback_dual_monoidalV2 g
  obtain ⟨-, ⟨e2⟩⟩ := (hPinv.pullback g).dual_monoidalV2

  exact ⟨e1 ≪≫ (λ_ _).symm ≪≫ whiskerRightIso eP.symm _ ≪≫ e2⟩

end Rigid

section Pow
variable {X : Scheme.{0}}

def tensorPowCongr {M N : X.Modules} (e : M ≅ N) : ∀ n : ℕ, M.tensorPow n ≅ N.tensorPow n
  | 0 => Iso.refl _
  | n + 1 => tensorPowCongr e n ⊗ᵢ e

def tensorPowTensor (M N : X.Modules) : ∀ n : ℕ, (M ⊗ N).tensorPow n ≅ M.tensorPow n ⊗ N.tensorPow n
  | 0 => (λ_ _).symm
  | n + 1 => (tensorPowTensor M N n ⊗ᵢ Iso.refl _) ≪≫ swapMiddle _ _ _ _

def tensorPowUnit : ∀ n : ℕ, (𝟙_ X.Modules).tensorPow n ≅ 𝟙_ X.Modules
  | 0 => Iso.refl _
  | n + 1 => (tensorPowUnit n ⊗ᵢ Iso.refl _) ≪≫ λ_ _

end Pow

end Symmetry

open Symmetry in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (𝓟 : (pullback f f).Modules) (h𝓟 : Scheme.Modules.IsInvertible 𝓟)
    (h₁ : Nonempty ((Scheme.Modules.pullback (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul ℓ)
          (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition))).obj 𝓟 ≅ mumfordBundle f L 𝓛))
    (h₂ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj 𝓟 ≅ 𝟙_ _))
    (h₃ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓟) ≅ 𝟙_ _)) :
    Nonempty ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓟 ≅ 𝓟) := by
  classical
  let s0 := sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k))
  let S := Scheme.Modules.pullback s0
  let σ := (pullbackSymmetry f f).hom
  let Sσ := Scheme.Modules.pullback σ
  let nℓ := pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul ℓ)
    (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition)
  have hσσ : σ ≫ σ = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd, Category.id_comp]
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, pullbackSymmetry_hom_comp_fst, Category.id_comp]
  have eσσ : ∀ M : (pullback f f).Modules, Sσ.obj (Sσ.obj M) ≅ M := fun M =>
    (Scheme.Modules.pullbackComp σ σ).app M ≪≫ (Scheme.Modules.pullbackCongr hσσ).app M ≪≫ (Scheme.Modules.pullbackId _).app M

  let 𝓟' := Sσ.obj 𝓟
  have h𝓟' : Scheme.Modules.IsInvertible 𝓟' := h𝓟.pullback σ
  have h₂' : Nonempty (S.obj 𝓟' ≅ 𝟙_ _) := h₃
  have h₃' : Nonempty (S.obj (Sσ.obj 𝓟') ≅ 𝟙_ _) := by
    obtain ⟨e⟩ := h₂; exact ⟨S.mapIso (eσσ 𝓟) ≪≫ e⟩

  obtain ⟨eP⟩ := AlgebraicGeometry.Polarisation.nonempty_pullback_oneProdNsmul_iso_tensorPow_of_birigidified
    k f L hc hA g hdim 𝓟 h𝓟 h₂ h₃ ℓ
  obtain ⟨eP'⟩ := AlgebraicGeometry.Polarisation.nonempty_pullback_oneProdNsmul_iso_tensorPow_of_birigidified
    k f L hc hA g hdim 𝓟' h𝓟' h₂' h₃' ℓ
  obtain ⟨eΛ⟩ := h₁
  obtain ⟨eΛσ⟩ := AlgebraicGeometry.Polarisation.nonempty_pullback_pullbackSymmetry_mumfordBundle_iso k f L hc 𝓛
  obtain ⟨epow⟩ := AlgebraicGeometry.Scheme.Modules.nonempty_pullback_tensorPow_iso_monoidalV2 σ 𝓟 ℓ
  have ePP : 𝓟'.tensorPow ℓ ≅ 𝓟.tensorPow ℓ :=
    epow.symm ≪≫ Sσ.mapIso (eP.symm ≪≫ eΛ) ≪≫ eΛσ ≪≫ eΛ.symm ≪≫ eP

  obtain ⟨hD, ⟨eD⟩⟩ := h𝓟.dual_monoidalV2
  let 𝓠 : (pullback f f).Modules := 𝓟' ⊗ Scheme.Modules.dual 𝓟
  have h𝓠 : Scheme.Modules.IsInvertible 𝓠 := h𝓟'.tensor_monoidalV2 hD
  have hpow : Nonempty (𝓠.tensorPow ℓ ≅ 𝟙_ _) :=
    ⟨tensorPowTensor _ _ ℓ ≪≫ (ePP ⊗ᵢ Iso.refl _) ≪≫ (tensorPowTensor _ _ ℓ).symm ≪≫ tensorPowCongr eD ℓ ≪≫ tensorPowUnit ℓ⟩
  have q1 : Nonempty (S.obj 𝓠 ≅ 𝟙_ _) := rigid_tensor s0 h₂' (rigid_dual h𝓟 s0 h₂)
  have q2 : Nonempty (S.obj (Sσ.obj 𝓠) ≅ 𝟙_ _) := by
    have a : Nonempty (S.obj (Sσ.obj 𝓟') ≅ 𝟙_ _) := h₃'
    have b : Nonempty (S.obj (Sσ.obj (Scheme.Modules.dual 𝓟)) ≅ 𝟙_ _) := by
      obtain ⟨eσD⟩ := h𝓟.pullback_dual_monoidalV2 σ
      obtain ⟨e⟩ := rigid_dual h𝓟' s0 h₃
      exact ⟨S.mapIso eσD ≪≫ e⟩
    obtain ⟨e⟩ := rigid_tensor s0 a b
    exact ⟨S.mapIso (Scheme.Modules.pullbackTensorObjIso σ _ _) ≪≫ e⟩
  obtain ⟨e𝓠⟩ := AlgebraicGeometry.Polarisation.nonempty_iso_unit_of_tensorPow_iso_unit_of_birigidified k f L hc hA g hdim ℓ (Fact.out : ℓ.Prime).pos 𝓠 h𝓠 q1 q2 hpow
  exact ⟨isoOfTensorDual e𝓠 eD⟩
end
end S_AlgebraicGeometry_RiemannForm_nonempty_pullback_pullbackSymmetry_iso_of_pullback_oneProdNsmul_iso_mumfordBundle
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.RiemannForm.nonempty_pullback_pullbackSymmetry_iso_of_pullback_oneProdNsmul_iso_mumfordBundle
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (𝓟 : (pullback f f).Modules) (h𝓟 : Scheme.Modules.IsInvertible 𝓟)
    (h₁ : Nonempty ((Scheme.Modules.pullback (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul ℓ)
          (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition))).obj 𝓟 ≅ mumfordBundle f L 𝓛))
    (h₂ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj 𝓟 ≅ 𝟙_ _))
    (h₃ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓟) ≅ 𝟙_ _)) :
    Nonempty ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓟 ≅ 𝓟) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RiemannForm_nonempty_pullback_pullbackSymmetry_iso_of_pullback_oneProdNsmul_iso_mumfordBundle.solution
end
