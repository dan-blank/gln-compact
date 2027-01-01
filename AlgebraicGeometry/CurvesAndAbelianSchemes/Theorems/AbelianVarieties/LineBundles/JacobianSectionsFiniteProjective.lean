import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.FramedPolarisedAbelianScheme
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianDescentToFinitelyGeneratedSubalgebra
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.ProjectiveSectionsOfVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.CechCohomology.JacobianVanishingForVeryAmple
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.GlobalSectionsBaseChange
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_finite_and_projective_sections_of_closedImmersionBySections_type0


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

namespace SectionsFiniteProjective

theorem finite_and_projective_sections_of_isPullback_of_iso
    {R₀ : Type} [CommRing R₀] [IsNoetherianRing R₀] {A₀ : Scheme} {f₀ : A₀ ⟶ Spec (CommRingCat.of R₀)}
    (L₀ : RelativeGroupLaw R₀ f₀) (hA₀ : AbelianSchemePropertyBundle R₀ f₀)
    (𝓛₀ : A₀.Modules) (hinv₀ : Scheme.Modules.IsInvertible 𝓛₀) (hva₀ : Scheme.Modules.ClosedImmersionBySections 𝓛₀ f₀)
    {S : Type} [CommRing S] (φ : R₀ →+* S) {A : Scheme} (f : A ⟶ Spec (CommRingCat.of S)) (gA₀ : A ⟶ A₀)
    (hg₀ : IsPullback gA₀ f f₀ (Spec.map (CommRingCat.ofHom φ)))
    (𝓛 : A.Modules) (e₀ : (Scheme.Modules.pullback gA₀).obj 𝓛₀ ≅ 𝓛) :
    letI : Module S Γ(𝓛, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
    Module.Finite S Γ(𝓛, ⊤) ∧ Module.Projective S Γ(𝓛, ⊤) := by
  have : IsProper f₀ := hA₀.proper
  have : Smooth f₀ := hA₀.smooth

  have hN3 :=
    AlgebraicGeometry.Scheme.Modules.finite_projective_sections_and_baseChange_of_vanishing
      f₀ 𝓛₀ (fun x => hinv₀.exists_trivialization x)
      (fun K _ _ =>
        GoodReductionJacobian.AbelianSchemePropertyBundle.exists_forall_subsingleton_HSucc_pullback_fst_of_closedImmersionBySections
          L₀ hA₀ 𝓛₀ hinv₀ hva₀ K)

  obtain ⟨eS, -⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_linearEquiv_tensorProduct_sections_pullback_of_isPullback
      f₀ 𝓛₀ hN3.2 S φ A f gA₀ hg₀

  let algS : Algebra R₀ S := φ.toAlgebra
  let mΓ₀ : Module R₀ Γ(𝓛₀, ⊤) :=
    Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of R₀)).inv ≫ f₀.appTop).hom
  let mΓ : Module S Γ(𝓛, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
  let m1 : Module S Γ((Scheme.Modules.pullback gA₀).obj 𝓛₀, gA₀ ⁻¹ᵁ ⊤) :=
    Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appLE ⊤ (gA₀ ⁻¹ᵁ ⊤) le_top).hom

  have hfp₀ : Module.Finite R₀ Γ(𝓛₀, ⊤) ∧ Module.Projective R₀ Γ(𝓛₀, ⊤) := by
    have key : ∀ (ρ : R₀ →+* Γ(A₀, ⊤)),
        ρ = ((Scheme.ΓSpecIso (.of R₀)).inv ≫ f₀.appLE ⊤ ⊤ le_top).hom →
        letI : Module R₀ Γ(𝓛₀, ⊤) := Module.compHom _ ρ
        Module.Finite R₀ Γ(𝓛₀, ⊤) ∧ Module.Projective R₀ Γ(𝓛₀, ⊤) := by
      intro ρ hρ
      subst hρ
      exact hN3.1
    have hρ : ((Scheme.ΓSpecIso (.of R₀)).inv ≫ f₀.appTop).hom =
        ((Scheme.ΓSpecIso (.of R₀)).inv ≫ f₀.appLE ⊤ ⊤ le_top).hom := by
      have h : f₀.appLE ⊤ ⊤ le_top = f₀.appTop := (Scheme.Hom.app_eq_appLE f₀).symm
      rw [h]
    exact key _ hρ

  have happLE : f.appLE ⊤ (gA₀ ⁻¹ᵁ ⊤) le_top = f.appTop := (Scheme.Hom.app_eq_appLE f).symm
  let α₀ : Γ((Scheme.Modules.pullback gA₀).obj 𝓛₀, gA₀ ⁻¹ᵁ ⊤) →ₗ[S] Γ(𝓛, ⊤) :=
    { toFun := fun y => e₀.hom.app ⊤ y
      map_add' := fun y y' => map_add _ y y'
      map_smul' := fun s y => by
        change e₀.hom.app ⊤
            (((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appLE ⊤ (gA₀ ⁻¹ᵁ ⊤) le_top) s • y) =
          ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop) s • e₀.hom.app ⊤ y
        erw [Scheme.Modules.Hom.app_smul]
        rw [happLE]
        rfl }
  have hα₀ : Function.Bijective α₀ := ConcreteCategory.bijective_of_isIso (e₀.hom.app ⊤)
  let α : S ⊗[R₀] Γ(𝓛₀, ⊤) ≃ₗ[S] Γ(𝓛, ⊤) := eS.trans (LinearEquiv.ofBijective α₀ hα₀)

  have hF₀ : Module.Finite R₀ Γ(𝓛₀, ⊤) := hfp₀.1
  have hP₀ : Module.Projective R₀ Γ(𝓛₀, ⊤) := hfp₀.2
  have hF : Module.Finite S (S ⊗[R₀] Γ(𝓛₀, ⊤)) := inferInstance
  have hP : Module.Projective S (S ⊗[R₀] Γ(𝓛₀, ⊤)) := inferInstance
  exact ⟨Module.Finite.equiv α, Module.Projective.of_equiv α⟩

end SectionsFiniteProjective

theorem solution
    {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f) :
    letI : Module S Γ(𝓛, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
    Module.Finite S Γ(𝓛, ⊤) ∧ Module.Projective S Γ(𝓛, ⊤) := by

  obtain ⟨S₀, hfg, A₀, f₀, L₀, hA₀, hgc, 𝓛₀, hinv₀, hva₀, gA₀, hg₀, hcomm, hmul, ⟨e₀⟩⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_fg_subalgebra_abelianScheme_closedImmersionBySections_pullback_iso
      L hA 𝓛 hinv hva
  have : Algebra.FiniteType ℤ ↥S₀ := (Subalgebra.fg_iff_finiteType S₀).mp hfg
  have : IsNoetherianRing ↥S₀ := Algebra.FiniteType.isNoetherianRing ℤ ↥S₀
  exact SectionsFiniteProjective.finite_and_projective_sections_of_isPullback_of_iso
    L₀ hA₀ 𝓛₀ hinv₀ hva₀ (algebraMap ↥S₀ S) f gA₀ hg₀ 𝓛 e₀
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_finite_and_projective_sections_of_closedImmersionBySections_type0
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.finite_projective_sections_of_closedImmersion_universe_zero
    {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f) :
    letI : Module S Γ(𝓛, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
    Module.Finite S Γ(𝓛, ⊤) ∧ Module.Projective S Γ(𝓛, ⊤) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_finite_and_projective_sections_of_closedImmersionBySections_type0.solution
end
