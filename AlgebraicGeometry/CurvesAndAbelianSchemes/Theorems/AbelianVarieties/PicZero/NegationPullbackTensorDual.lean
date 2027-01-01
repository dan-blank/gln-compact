import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.TranslateTensorDual
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.PicZeroNegationDual
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticModuli
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_inPicZero_pullback_negMor_tensor_dual


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation CerednikDrinfeld.QM"

namespace NegPullbackDualTensorIsos

p2m_open "CategoryTheory.MonoidalCategory"

section cat
variable {C : Type*} [Category C] [MonoidalCategory C]

noncomputable def swapMiddle [BraidedCategory C] (W X Y Z : C) : (W ⊗ X) ⊗ (Y ⊗ Z) ≅ (W ⊗ Y) ⊗ (X ⊗ Z) :=
  α_ W X (Y ⊗ Z) ≪≫ whiskerLeftIso W ((α_ X Y Z).symm ≪≫ whiskerRightIso (β_ X Y) Z ≪≫ α_ Y X Z) ≪≫
    (α_ W Y (X ⊗ Z)).symm

noncomputable def isoOfTensorIsoUnit [BraidedCategory C] {A B D : C} (eB : A ⊗ B ≅ 𝟙_ C) (eD : A ⊗ D ≅ 𝟙_ C) : B ≅ D :=
  (λ_ B).symm ≪≫ whiskerRightIso ((β_ D A ≪≫ eD).symm) B ≪≫ α_ D A B ≪≫ whiskerLeftIso D eB ≪≫ ρ_ D
end cat

theorem nonempty_dual_iso {X : Scheme.{0}} {M M' : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (hM' : Scheme.Modules.IsInvertible M') (e : M ≅ M') : Nonempty (Scheme.Modules.dual M ≅ Scheme.Modules.dual M') := by
  obtain ⟨-, ⟨eM⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 hM
  obtain ⟨-, ⟨eM'⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 hM'
  exact ⟨(isoOfTensorIsoUnit eM' ((e.symm ⊗ᵢ Iso.refl _) ≪≫ eM)).symm⟩

theorem nonempty_dual_tensor_iso {X : Scheme.{0}} {M M' : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (hM' : Scheme.Modules.IsInvertible M') :
    Nonempty (Scheme.Modules.dual (M ⊗ M') ≅ Scheme.Modules.dual M ⊗ Scheme.Modules.dual M') := by
  obtain ⟨-, ⟨e₁⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 hM
  obtain ⟨-, ⟨e₂⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 hM'
  obtain ⟨-, ⟨e₁₂⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 (Scheme.Modules.IsInvertible.tensor_monoidalV2 hM hM')
  exact ⟨isoOfTensorIsoUnit e₁₂ (swapMiddle _ _ _ _ ≪≫ (e₁ ⊗ᵢ e₂) ≪≫ λ_ _)⟩

theorem inv_natural {R₀ : Type} [CommRing R₀] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R₀)}
    (G : RelativeGroupLaw R₀ f) {T T' : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R₀)) (t' : T' ⟶ Spec (CommRingCat.of R₀))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x) = G.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  let := G.pointGroup t'
  have h : GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x) * GoodReductionJacobian.schemeHomOverComp ψ hψ x = 1 := by
    show G.mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x)) (GoodReductionJacobian.schemeHomOverComp ψ hψ x) = G.one t'
    rw [← G.mul_natural t t' ψ hψ, G.inv_mul_cancel, G.one_natural t t' ψ hψ]
  show GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x) = (GoodReductionJacobian.schemeHomOverComp ψ hψ x)⁻¹
  exact (inv_eq_of_mul_eq_one_left h).symm

end NegPullbackDualTensorIsos

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    InPicZero f L ((Scheme.Modules.pullback (negMor f L)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) := by
  obtain ⟨hd, ⟨eM⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 h𝓛
  refine ⟨Scheme.Modules.IsInvertible.tensor_monoidalV2 (h𝓛.pullback _) hd, fun y => ?_⟩

  let e₁ := (𝟙 (Spec (CommRingCat.of k)))
  let N := negMor f L
  let D := Scheme.Modules.dual 𝓛
  let y' := L.inv e₁ y
  let T : SchemeHomOver e₁ f → (A ⟶ A) := fun z => L.translate z
  have hN : N ≫ f = f := negMor_over f L
  let pt : SchemeHomOver e₁ f → SchemeHomOver f f := fun z => ⟨f ≫ z.1, by rw [Category.assoc, z.2, Category.comp_id]⟩
  have hpt_comp : ∀ z, GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) z = pt z := fun z => Subtype.ext rfl

  let φ : SchemeHomOver e₁ f → A.Modules := fun z => (Scheme.Modules.pullback (T z)).obj 𝓛 ⊗ D
  have hTz : ∀ z, Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (T z)).obj 𝓛) := fun z => h𝓛.pullback _
  have hφ : ∀ z, Scheme.Modules.IsInvertible (φ z) := fun z => Scheme.Modules.IsInvertible.tensor_monoidalV2 (hTz z) hd
  have unφ : ∀ z, φ z ⊗ 𝓛 ≅ (Scheme.Modules.pullback (T z)).obj 𝓛 := fun z =>
    α_ _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ (β_ _ _ ≪≫ eM)) ≪≫ ρ_ _

  have hTN : T y ≫ N = N ≫ T y' := by
    let := L.pointGroup f
    have hL := NegPullbackDualTensorIsos.inv_natural L f f (T y) (L.translate_over y) RelativeGroupLaw.idPoint
    have hL1 : GoodReductionJacobian.schemeHomOverComp (T y) (L.translate_over y) RelativeGroupLaw.idPoint =
        L.mul f RelativeGroupLaw.idPoint (pt y) := by
      apply Subtype.ext; show L.translate y ≫ 𝟙 A = L.translate y; rw [Category.comp_id]
    rw [hL1] at hL
    have hR := L.mul_natural f f N hN RelativeGroupLaw.idPoint (pt y')
    have hR1 : GoodReductionJacobian.schemeHomOverComp N hN RelativeGroupLaw.idPoint = L.inv f RelativeGroupLaw.idPoint := by
      apply Subtype.ext; show N ≫ 𝟙 A = N; rw [Category.comp_id]
    have hR2 : GoodReductionJacobian.schemeHomOverComp N hN (pt y') = pt y' := by
      apply Subtype.ext; show N ≫ (f ≫ y'.1) = f ≫ y'.1; rw [← Category.assoc, hN]
    rw [hR1, hR2] at hR
    have hy' : pt y' = L.inv f (pt y) := by
      rw [← hpt_comp, ← hpt_comp]
      exact NegPullbackDualTensorIsos.inv_natural L e₁ f f (Category.comp_id f) y
    rw [hy'] at hR
    have hgrp : L.inv f (L.mul f RelativeGroupLaw.idPoint (pt y)) =
        L.mul f (L.inv f RelativeGroupLaw.idPoint) (L.inv f (pt y)) := by
      show (RelativeGroupLaw.idPoint * pt y)⁻¹ = RelativeGroupLaw.idPoint⁻¹ * (pt y)⁻¹
      rw [mul_inv_rev]
      exact hc _ _ _
    have h3 : (GoodReductionJacobian.schemeHomOverComp (T y) (L.translate_over y) (L.inv f RelativeGroupLaw.idPoint)).1 =
        (GoodReductionJacobian.schemeHomOverComp N hN (L.mul f RelativeGroupLaw.idPoint (pt y'))).1 := by
      rw [hL, hgrp, hy', hR]
    exact h3

  have hTT : L.translate (L.mul e₁ y' y) = 𝟙 A := by
    rw [show L.mul e₁ y' y = L.one e₁ from L.inv_mul_cancel e₁ y, L.translate_one]

  obtain ⟨S⟩ := nonempty_pullback_translate_mul_tensor_iso k f L hc hA 𝓛 h𝓛 y' y
  let eSq : (Scheme.Modules.pullback (T y')).obj 𝓛 ⊗ (Scheme.Modules.pullback (T y)).obj 𝓛 ≅ 𝓛 ⊗ 𝓛 :=
    S.symm ≪≫ (((Scheme.Modules.pullbackCongr hTT).app 𝓛 ≪≫ (Scheme.Modules.pullbackId A).app 𝓛) ⊗ᵢ Iso.refl _)

  let eφφ : φ y' ⊗ φ y ≅ 𝟙_ A.Modules :=
    NegPullbackDualTensorIsos.swapMiddle _ _ _ _ ≪≫ (eSq ⊗ᵢ Iso.refl _) ≪≫ NegPullbackDualTensorIsos.swapMiddle _ _ _ _ ≪≫ (eM ⊗ᵢ eM) ≪≫ λ_ _
  obtain ⟨hdφ', ⟨eφ'⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 (hφ y')
  let eE : Scheme.Modules.dual (φ y') ≅ φ y := NegPullbackDualTensorIsos.isoOfTensorIsoUnit eφ' eφφ
  obtain ⟨-, ⟨eφ⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 (hφ y)

  obtain ⟨eK⟩ := nonempty_pullback_negMor_iso_dual_of_inPicZero k f L hc hA (φ y')
    (inPicZero_pullback_translate_tensor_dual k f L hc hA 𝓛 h𝓛 y')

  let eB : (Scheme.Modules.pullback (T y)).obj ((Scheme.Modules.pullback N).obj 𝓛) ≅
      (Scheme.Modules.pullback N).obj ((Scheme.Modules.pullback (T y')).obj 𝓛) :=
    (Scheme.Modules.pullbackComp (T y) N).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr hTN).app 𝓛 ≪≫
      ((Scheme.Modules.pullbackComp N (T y')).app 𝓛).symm
  let eC : (Scheme.Modules.pullback N).obj ((Scheme.Modules.pullback (T y')).obj 𝓛) ≅
      φ y ⊗ (Scheme.Modules.pullback N).obj 𝓛 :=
    (Scheme.Modules.pullback N).mapIso (unφ y').symm ≪≫ Scheme.Modules.pullbackTensorObjIso N _ _ ≪≫ ((eK ≪≫ eE) ⊗ᵢ Iso.refl _)
  obtain ⟨ePD⟩ := Scheme.Modules.IsInvertible.pullback_dual_monoidalV2 (T y) h𝓛
  obtain ⟨eDI⟩ := NegPullbackDualTensorIsos.nonempty_dual_iso (hTz y)
    (Scheme.Modules.IsInvertible.tensor_monoidalV2 (hφ y) h𝓛) (unφ y).symm
  obtain ⟨eDT⟩ := NegPullbackDualTensorIsos.nonempty_dual_tensor_iso (hφ y) h𝓛
  let eDD : (Scheme.Modules.pullback (T y)).obj D ≅ Scheme.Modules.dual (φ y) ⊗ D := ePD ≪≫ eDI ≪≫ eDT

  exact ⟨Scheme.Modules.pullbackTensorObjIso (T y) _ _ ≪≫ ((eB ≪≫ eC) ⊗ᵢ eDD) ≪≫
    NegPullbackDualTensorIsos.swapMiddle _ _ _ _ ≪≫ (eφ ⊗ᵢ Iso.refl _) ≪≫ λ_ _⟩
end S_AlgebraicGeometry_Polarisation_inPicZero_pullback_negMor_tensor_dual
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra
  GoodReductionJacobian AlgebraicGeometry.Polarisation CerednikDrinfeld.QM

theorem AlgebraicGeometry.Polarisation.inPicZero_pullback_negMor_tensor_dual
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    InPicZero f L ((Scheme.Modules.pullback (negMor f L)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_inPicZero_pullback_negMor_tensor_dual.solution
end
