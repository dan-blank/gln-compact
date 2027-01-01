import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianRigidifiedLineBundleCriterion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RigidifiedLineBundles.PicardTrivialLocusFinitePresentation
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_LocIsoOnBase_of_pullback_of_isPullback_of_injective


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.RelPicard"

namespace LocIsoOnBaseDescent

theorem locIsoOnBase_of_iso {R : Type} [CommRing R] {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of R))
    {M M' : X.Modules} (e : M ≅ M') : LocIsoOnBase g M M' :=
  fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback (g ⁻¹ᵁ ⊤).ι).mapIso e⟩⟩

theorem isIso_of_isClosedImmersion_of_comp_eq_specMap {T R : Type} [CommRing T] [CommRing R] (φ : T →+* R)
    (hφ : Function.Injective φ) {Z : Scheme.{0}} (ι : Z ⟶ Spec (CommRingCat.of T)) [IsClosedImmersion ι]
    (ψ₀ : Spec (CommRingCat.of R) ⟶ Z) (h : ψ₀ ≫ ι = Spec.map (CommRingCat.ofHom φ)) : IsIso ι := by
  apply IsClosedImmersion.isIso_of_injective_of_isAffine

  have nat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
  have hinjφ : Function.Injective ((Spec.map (CommRingCat.ofHom φ)).appTop) := by
    intro a b hab
    have h1 := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of T)).hom).1
    apply h1
    apply hφ
    have := congrArg (fun k => (k : _ → _) a) (congrArg (fun k => (ConcreteCategory.hom k : _ → _)) nat)
    have hb := congrArg (fun k => (k : _ → _) b) (congrArg (fun k => (ConcreteCategory.hom k : _ → _)) nat)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom] at this hb
    rw [← this, ← hb, hab]
  intro a b hab
  apply hinjφ
  rw [← h]
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, hab]

end LocIsoOnBaseDescent

open LocIsoOnBaseDescent in
theorem solution
    {T R : Type} [CommRing T] [CommRing R] (φ : T →+* R) (hφ : Function.Injective φ)
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of T)} (L : RelativeGroupLaw T f) (hA : AbelianSchemePropertyBundle T f)
    (𝓜 𝓝 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (h𝓝 : Scheme.Modules.IsInvertible 𝓝)
    {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R)} (g : A' ⟶ A)
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    (h : LocIsoOnBase f' ((Scheme.Modules.pullback g).obj 𝓜) ((Scheme.Modules.pullback g).obj 𝓝)) :
    LocIsoOnBase f 𝓜 𝓝 := by

  obtain ⟨M, hM⟩ :=
    AbelianSchemePropertyBundle.exists_rigidifiedLineBundle_forall_locIsoOnBase_pullback_iff L hA 𝓜 𝓝 h𝓜 h𝓝
  have hR := (hM R φ g hg).mp h

  obtain ⟨Z, ι, hι, -, hZ⟩ :=
    RigidifiedLineBundle.exists_isClosedImmersion_locallyOfFinitePresentation_forall_iff_of_locallyOfFinitePresentation
      L hA (𝟙 (Spec (CommRingCat.of T))) M
  have := hι

  obtain ⟨ψ₀, hψ₀⟩ := (hZ (Spec.map (CommRingCat.ofHom φ)) ⟨Spec.map (CommRingCat.ofHom φ), Category.comp_id _⟩).mp hR
  have : IsIso ι := isIso_of_isClosedImmersion_of_comp_eq_specMap φ hφ ι ψ₀ hψ₀

  have hT := (hZ (Spec.map (CommRingCat.ofHom (RingHom.id T)))
      ⟨Spec.map (CommRingCat.ofHom (RingHom.id T)), Category.comp_id _⟩).mpr
    ⟨Spec.map (CommRingCat.ofHom (RingHom.id T)) ≫ inv ι, by simp⟩
  have hg1 : IsPullback (𝟙 A) f f (Spec.map (CommRingCat.ofHom (RingHom.id T))) := by
    rw [CommRingCat.ofHom_id, Spec.map_id]
    exact IsPullback.of_id_fst
  have H := (hM T (RingHom.id T) (𝟙 A) hg1).mpr hT

  have E := AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence f
  exact E.trans (locIsoOnBase_of_iso f ((Scheme.Modules.pullbackId A).app 𝓜).symm)
    (E.trans H (locIsoOnBase_of_iso f ((Scheme.Modules.pullbackId A).app 𝓝)))
end S_AlgebraicGeometry_Polarisation_LocIsoOnBase_of_pullback_of_isPullback_of_injective
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.LocIsoOnBase.of_pullback_of_isPullback_of_injective
    {T R : Type} [CommRing T] [CommRing R] (φ : T →+* R) (hφ : Function.Injective φ)
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of T)} (L : RelativeGroupLaw T f) (hA : AbelianSchemePropertyBundle T f)
    (𝓜 𝓝 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (h𝓝 : Scheme.Modules.IsInvertible 𝓝)
    {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R)} (g : A' ⟶ A)
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    (h : LocIsoOnBase f' ((Scheme.Modules.pullback g).obj 𝓜) ((Scheme.Modules.pullback g).obj 𝓝)) :
    LocIsoOnBase f 𝓜 𝓝 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_LocIsoOnBase_of_pullback_of_isPullback_of_injective.solution
end
