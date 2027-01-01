import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfBaseChange
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_bijective_specIso_inv_comp_appTop_of_isPullback


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian

theorem solution
    {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    (hA : AbelianSchemePropertyBundle S f)
    {T : Type u} [CommRing T] (φ : S →+* T)
    {A' : Scheme.{u}} (f' : A' ⟶ Spec (CommRingCat.of T)) (g : A' ⟶ A)
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ))) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫ f'.appTop).hom := by
  classical
  let : Algebra S T := φ.toAlgebra
  let e := hg.isoPullback
  have hf' : f' = e.hom ≫ pullback.snd f (Spec.map (CommRingCat.ofHom φ)) := (hg.isoPullback_hom_snd).symm
  have happ : f'.appTop = (pullback.snd f (Spec.map (CommRingCat.ofHom φ))).appTop ≫ e.hom.appTop := by
    rw [hf', Scheme.Hom.comp_appTop]

  let inst₀ : Algebra T ((pullback f (Scheme.TwoAffineOpenCover.specMap S T)).presheaf.obj (Opposite.op ⊤)) :=
    Scheme.TwoAffineOpenCover.algebraOfHom (pullback.snd f (Scheme.TwoAffineOpenCover.specMap S T)) ⊤
  have H := hA.bijective_algebraMap_sections_pullback T
  have hm : (pullback f (Spec.map (CommRingCat.ofHom φ))).presheaf.map
      (homOfLE (le_top : (⊤ : (pullback f (Spec.map (CommRingCat.ofHom φ))).Opens) ≤
        pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ⁻¹ᵁ ⊤)).op = 𝟙 _ :=
    (pullback f (Spec.map (CommRingCat.ofHom φ))).presheaf.map_id _
  have happLE : (pullback.snd f (Spec.map (CommRingCat.ofHom φ))).appLE ⊤ ⊤ le_top =
      (pullback.snd f (Spec.map (CommRingCat.ofHom φ))).appTop := by
    rw [Scheme.Hom.appLE]
    exact (congrArg (fun m => (pullback.snd f (Spec.map (CommRingCat.ofHom φ))).app ⊤ ≫ m) hm).trans
      (Category.comp_id _)
  have hfun : ∀ t : T, ((Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫ f'.appTop).hom t =
      e.hom.appTop.hom ((algebraMap T ((pullback f (Scheme.TwoAffineOpenCover.specMap S T)).presheaf.obj (Opposite.op ⊤))) t) := by
    intro t
    change f'.appTop ((Scheme.ΓSpecIso (CommRingCat.of T)).inv t) =
      e.hom.appTop (((pullback.snd f (Spec.map (CommRingCat.ofHom φ))).appLE ⊤ ⊤ le_top)
        ((Scheme.ΓSpecIso (CommRingCat.of T)).inv t))
    rw [happ, happLE]
    rfl
  have hb : Function.Bijective (e.hom.appTop).hom := ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)
  have hcomp : ((Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫ f'.appTop).hom =
      (e.hom.appTop).hom ∘ (algebraMap T ((pullback f (Scheme.TwoAffineOpenCover.specMap S T)).presheaf.obj (Opposite.op ⊤))) := funext hfun
  rw [show Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫ f'.appTop).hom ↔
      Function.Bijective (⇑((Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫ f'.appTop).hom) from Iff.rfl, hcomp]
  exact hb.comp H
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_bijective_specIso_inv_comp_appTop_of_isPullback
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.bijective_specIso_inv_comp_appTop_of_isPullback
    {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    (hA : AbelianSchemePropertyBundle S f)
    {T : Type u} [CommRing T] (φ : S →+* T)
    {A' : Scheme.{u}} (f' : A' ⟶ Spec (CommRingCat.of T)) (g : A' ⟶ A)
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ))) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫ f'.appTop).hom := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_bijective_specIso_inv_comp_appTop_of_isPullback.solution
end
