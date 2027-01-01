import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TheoremOfTheSquare
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticModuli
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_iso_and_nonempty_iso_pullback_translate_of_nsmulPt_two


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation CerednikDrinfeld.QM"

namespace TranslateComposition

theorem translate_comp_translate {k : Type} [Field k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    L.translate y ≫ L.translate x = L.translate (L.mul (𝟙 _) y x) := by

  let pt : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f → SchemeHomOver f f := fun z =>
    ⟨f ≫ z.1, by rw [Category.assoc, z.2, Category.comp_id]⟩
  have hT : ∀ z, L.translate z = (L.mul f RelativeGroupLaw.idPoint (pt z)).1 := fun z => rfl
  have hψ : L.translate y ≫ f = f := L.translate_over y
  have h1 := L.mul_natural f f (L.translate y) hψ RelativeGroupLaw.idPoint (pt x)
  have hid : GoodReductionJacobian.schemeHomOverComp (L.translate y) hψ RelativeGroupLaw.idPoint =
      L.mul f RelativeGroupLaw.idPoint (pt y) := by
    apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe]
    show L.translate y ≫ 𝟙 A = _
    rw [Category.comp_id]; rfl
  have hx : GoodReductionJacobian.schemeHomOverComp (L.translate y) hψ (pt x) = pt x := by
    apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe]
    show L.translate y ≫ (f ≫ x.1) = f ≫ x.1
    rw [← Category.assoc, hψ]
  rw [hid, hx, L.mul_assoc] at h1
  have h2 := L.mul_natural (𝟙 _) f f (Category.comp_id f) y x
  have hy' : GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) y = pt y := Subtype.ext rfl
  have hx' : GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) x = pt x := Subtype.ext rfl
  rw [hy', hx'] at h2
  have h3 : pt (L.mul (𝟙 _) y x) = L.mul f (pt y) (pt x) := by
    rw [← h2]; exact Subtype.ext rfl
  rw [hT y, hT x, hT (L.mul _ y x), h3, ← h1, GoodReductionJacobian.schemeHomOverComp_coe]
  rfl

end TranslateComposition

namespace TwoTorsionTranslateSymmetry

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

end TwoTorsionTranslateSymmetry

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hxy : nsmulPt L (𝟙 (Spec (CommRingCat.of k))) 2 x = y)
    (hν : Nonempty (((Scheme.Modules.pullback (negMor f L)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) ⊗ 𝓛 ≅
      (Scheme.Modules.pullback (L.translate y)).obj 𝓛)) :
    Nonempty ((Scheme.Modules.pullback (negMor f L)).obj ((Scheme.Modules.pullback (L.translate x)).obj 𝓛) ≅
        (Scheme.Modules.pullback (L.translate x)).obj 𝓛) ∧
    Nonempty ((Scheme.Modules.pullback (L.translate x)).obj 𝓛 ⊗
          (Scheme.Modules.pullback (negMor f L)).obj ((Scheme.Modules.pullback (L.translate x)).obj 𝓛) ≅
        𝓛 ⊗ (Scheme.Modules.pullback (negMor f L)).obj 𝓛) := by
  obtain ⟨eν⟩ := hν
  obtain ⟨hd, ⟨eM⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 h𝓛

  let e₁ := (𝟙 (Spec (CommRingCat.of k)))
  let N := negMor f L
  let Tx := L.translate x
  let x' := L.inv e₁ x
  let Tx' := L.translate x'
  let Ty := L.translate y
  have hN : N ≫ f = f := negMor_over f L

  let pt : SchemeHomOver e₁ f → SchemeHomOver f f := fun z => ⟨f ≫ z.1, by rw [Category.assoc, z.2, Category.comp_id]⟩
  have hT : ∀ z, L.translate z = (L.mul f RelativeGroupLaw.idPoint (pt z)).1 := fun z => rfl
  have hpt_comp : ∀ z, GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) z = pt z := fun z => Subtype.ext rfl

  have hy : y = L.mul e₁ x x := by
    rw [← hxy]
    show L.mul e₁ (L.mul e₁ (L.one e₁) x) x = L.mul e₁ x x
    rw [L.one_mul]

  have hNT : N ≫ Tx = Tx' ≫ N := by
    let := L.pointGroup f

    have hL := L.mul_natural f f N hN RelativeGroupLaw.idPoint (pt x)
    have hL1 : GoodReductionJacobian.schemeHomOverComp N hN RelativeGroupLaw.idPoint = L.inv f RelativeGroupLaw.idPoint := by
      apply Subtype.ext; show N ≫ 𝟙 A = N; rw [Category.comp_id]
    have hL2 : GoodReductionJacobian.schemeHomOverComp N hN (pt x) = pt x := by
      apply Subtype.ext; show N ≫ (f ≫ x.1) = f ≫ x.1; rw [← Category.assoc, hN]
    rw [hL1, hL2] at hL

    have hR := TwoTorsionTranslateSymmetry.inv_natural L f f Tx' (L.translate_over x') RelativeGroupLaw.idPoint
    have hR1 : GoodReductionJacobian.schemeHomOverComp Tx' (L.translate_over x') RelativeGroupLaw.idPoint =
        L.mul f RelativeGroupLaw.idPoint (pt x') := by
      apply Subtype.ext; show Tx' ≫ 𝟙 A = Tx'; rw [Category.comp_id]
    rw [hR1] at hR
    have hx' : pt x' = L.inv f (pt x) := by
      rw [← hpt_comp, ← hpt_comp]
      exact TwoTorsionTranslateSymmetry.inv_natural L e₁ f f (Category.comp_id f) x
    rw [hx'] at hR
    have hgrp : L.mul f (L.inv f RelativeGroupLaw.idPoint) (pt x) =
        L.inv f (L.mul f RelativeGroupLaw.idPoint (L.inv f (pt x))) := by
      show (RelativeGroupLaw.idPoint)⁻¹ * pt x = (RelativeGroupLaw.idPoint * (pt x)⁻¹)⁻¹
      rw [mul_inv_rev, inv_inv]
      exact hc _ _ _
    have h3 : (GoodReductionJacobian.schemeHomOverComp N hN (L.mul f RelativeGroupLaw.idPoint (pt x))).1 =
        (GoodReductionJacobian.schemeHomOverComp Tx' (L.translate_over x') (L.inv f RelativeGroupLaw.idPoint)).1 := by
      rw [hL, hR, hgrp]
    exact h3

  have hTT : Tx' ≫ Ty = Tx := by
    show L.translate x' ≫ L.translate y = L.translate x
    rw [TranslateComposition.translate_comp_translate, hy]
    congr 1
    let := L.pointGroup e₁
    show x⁻¹ * (x * x) = x
    rw [← mul_assoc, inv_mul_cancel, one_mul]

  let eNy : (Scheme.Modules.pullback N).obj 𝓛 ≅ (Scheme.Modules.pullback Ty).obj 𝓛 :=
    (ρ_ _).symm ≪≫ (Iso.refl _ ⊗ᵢ (β_ _ _ ≪≫ eM).symm) ≪≫ (α_ _ _ _).symm ≪≫ eν

  let e1 : (Scheme.Modules.pullback N).obj ((Scheme.Modules.pullback Tx).obj 𝓛) ≅ (Scheme.Modules.pullback Tx).obj 𝓛 :=
    (Scheme.Modules.pullbackComp N Tx).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr hNT).app 𝓛 ≪≫
      ((Scheme.Modules.pullbackComp Tx' N).app 𝓛).symm ≪≫ (Scheme.Modules.pullback Tx').mapIso eNy ≪≫
      (Scheme.Modules.pullbackComp Tx' Ty).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr hTT).app 𝓛
  refine ⟨⟨e1⟩, ?_⟩

  obtain ⟨S⟩ := nonempty_pullback_translate_mul_tensor_iso k f L hc hA 𝓛 h𝓛 x x
  have hyT : L.translate (L.mul e₁ x x) = Ty := by rw [← hy]
  exact ⟨(Iso.refl _ ⊗ᵢ e1) ≪≫ S.symm ≪≫ ((Scheme.Modules.pullbackCongr hyT).app 𝓛 ⊗ᵢ Iso.refl _) ≪≫
    (eNy.symm ⊗ᵢ Iso.refl _) ≪≫ β_ _ _⟩
end S_AlgebraicGeometry_Polarisation_nonempty_iso_and_nonempty_iso_pullback_translate_of_nsmulPt_two
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra
  GoodReductionJacobian AlgebraicGeometry.Polarisation CerednikDrinfeld.QM

theorem AlgebraicGeometry.Polarisation.nonempty_iso_and_nonempty_iso_pullback_translate_of_nsmulPt_two
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hxy : nsmulPt L (𝟙 (Spec (CommRingCat.of k))) 2 x = y)
    (hν : Nonempty (((Scheme.Modules.pullback (negMor f L)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) ⊗ 𝓛 ≅
      (Scheme.Modules.pullback (L.translate y)).obj 𝓛)) :
    Nonempty ((Scheme.Modules.pullback (negMor f L)).obj ((Scheme.Modules.pullback (L.translate x)).obj 𝓛) ≅
        (Scheme.Modules.pullback (L.translate x)).obj 𝓛) ∧
    Nonempty ((Scheme.Modules.pullback (L.translate x)).obj 𝓛 ⊗
          (Scheme.Modules.pullback (negMor f L)).obj ((Scheme.Modules.pullback (L.translate x)).obj 𝓛) ≅
        𝓛 ⊗ (Scheme.Modules.pullback (negMor f L)).obj 𝓛) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_iso_and_nonempty_iso_pullback_translate_of_nsmulPt_two.solution
end
