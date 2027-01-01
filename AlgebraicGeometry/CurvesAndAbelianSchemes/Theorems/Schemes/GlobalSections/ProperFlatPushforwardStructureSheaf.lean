import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.ProperFlatFinitePresentationLocal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.BijectiveOfResidueFibre
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.BijectiveOfMaximalLocalizations
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.BijectiveOfAffineOpens
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.BijectiveOfRestriction
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.UniversallyClosedReducedConnected
namespace FermatProofs.S_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_forall_bijective_appTop_fiberToSpecResidueField

open AlgebraicGeometry CategoryTheory

universe u

open CategoryTheory.Limits TopologicalSpace

namespace H0AuxGen

theorem bijective_appTop_of_iso {P P' Y : Scheme.{u}} (e : P ≅ P') (s : P ⟶ Y) (s' : P' ⟶ Y) (w : e.hom ≫ s' = s)
    (h : Function.Bijective s'.appTop) : Function.Bijective s.appTop := by
  rw [← w, Scheme.Hom.comp_appTop]
  have : IsIso e.hom.appTop := ⟨⟨e.inv.appTop, by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id]; simp,
    by rw [← Scheme.Hom.comp_appTop, e.hom_inv_id]; simp⟩⟩
  have he : Function.Bijective e.hom.appTop := (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  show Function.Bijective (e.hom.appTop.hom ∘ s'.appTop.hom)
  exact he.comp h

theorem bijective_appTop_of_affine {X : Scheme.{u}} {R : CommRingCat.{u}}
    (q : X ⟶ Spec R) [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (h : ∀ {K : Type u} [Field K] (k : Spec (CommRingCat.of K) ⟶ Spec R), Function.Bijective (pullback.snd q k).appTop) :
    Function.Bijective q.appTop := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated q
  apply AlgebraicGeometry.bijective_appTop_of_forall_isMaximal q
  intro P _
  let A : Type u := Localization.AtPrime P
  let ιA : Spec (CommRingCat.of A) ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap (↑R) A))
  let qA := pullback.snd q ιA
  have : IsProper qA := MorphismProperty.pullback_snd _ _ inferInstance
  have : Flat qA := MorphismProperty.pullback_snd _ _ inferInstance
  have : LocallyOfFinitePresentation qA := MorphismProperty.pullback_snd _ _ inferInstance
  have : IsLocalRing (CommRingCat.of A) := (inferInstance : IsLocalRing A)
  apply AlgebraicGeometry.bijective_appTop_of_isProper_of_flat_of_locallyOfFinitePresentation_of_isLocalRing qA

  let mk : Spec (CommRingCat.of (A ⧸ IsLocalRing.maximalIdeal A)) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)))
  let : Field (A ⧸ IsLocalRing.maximalIdeal A) := Ideal.Quotient.field _
  have hk := h (mk ≫ ιA)
  exact bijective_appTop_of_iso (pullbackLeftPullbackSndIso q ιA mk) _ _ (pullbackLeftPullbackSndIso_hom_snd q ιA mk) hk

end H0AuxGen

theorem solution
    {X B : Scheme.{u}} (p : X ⟶ B) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (h : ∀ b : B, Function.Bijective (p.fiberToSpecResidueField b).appTop) (U : B.Opens) :
    Function.Bijective (p.app U) := by
  apply AlgebraicGeometry.bijective_app_of_forall_isAffineOpen p ?_ U
  intro V hV
  apply AlgebraicGeometry.bijective_app_of_bijective_appTop_morphismRestrict p V
  have : IsAffine (↑V : Scheme.{u}) := hV
  let e : (↑V : Scheme.{u}) ≅ Spec Γ(B, V) := hV.isoSpec
  let q : (↑(p ⁻¹ᵁ V) : Scheme.{u}) ⟶ Spec Γ(B, V) := (p ∣_ V) ≫ e.hom
  have hq : Function.Bijective q.appTop := by
    apply H0AuxGen.bijective_appTop_of_affine q
    intro K _ k

    let k' : Spec (CommRingCat.of K) ⟶ B := (k ≫ e.inv) ≫ V.ι
    have hP1 := AlgebraicGeometry.bijective_appTop_pullback_snd_of_bijective_appTop_fiberToSpecResidueField p k'
      (h (k'.base (IsLocalRing.closedPoint K)))

    have sq1 : IsPullback (pullback.fst q k) (pullback.snd q k) (p ∣_ V) (k ≫ e.inv) := by
      refine (IsPullback.of_hasPullback q k).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm ?_ ?_ ?_ ?_
      · simp
      · simp
      · simp [q]
      · simp
    have sq2 : IsPullback (p ⁻¹ᵁ V).ι (p ∣_ V) p V.ι := (isPullback_morphismRestrict p V).flip
    have big := sq1.paste_horiz sq2
    exact H0AuxGen.bijective_appTop_of_iso big.isoPullback _ _ (big.isoPullback_hom_snd) hP1

  rw [show q = (p ∣_ V) ≫ e.hom from rfl, Scheme.Hom.comp_appTop] at hq
  have : IsIso e.hom.appTop := ⟨⟨e.inv.appTop, by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id]; simp,
    by rw [← Scheme.Hom.comp_appTop, e.hom_inv_id]; simp⟩⟩
  have he : Function.Bijective e.hom.appTop := (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have : Function.Bijective ((p ∣_ V).appTop.hom ∘ e.hom.appTop.hom) := hq
  exact (Function.Bijective.of_comp_iff _ he).mp this
end S_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_forall_bijective_appTop_fiberToSpecResidueField
end FermatProofs
section

open AlgebraicGeometry CategoryTheory

universe u

theorem AlgebraicGeometry.bijective_app_of_isProper_of_flat_of_forall_bijective_appTop_fiberToSpecResidueField
    {X B : Scheme.{u}} (p : X ⟶ B) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (h : ∀ b : B, Function.Bijective (p.fiberToSpecResidueField b).appTop) (U : B.Opens) :
    Function.Bijective (p.app U) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_forall_bijective_appTop_fiberToSpecResidueField.solution
end
namespace FermatProofs.S_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected

open AlgebraicGeometry CategoryTheory

universe u

theorem solution
    {X B : Scheme.{u}} (p : X ⟶ B) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [GeometricallyReduced p] [GeometricallyConnected p] (U : B.Opens) :
    Function.Bijective (p.app U) := by
  refine bijective_app_of_isProper_of_flat_of_forall_bijective_appTop_fiberToSpecResidueField p
    (fun b ↦ ?_) U
  have : IsProper (p.fiberToSpecResidueField b) :=
    MorphismProperty.pullback_snd (P := @IsProper) _ _ inferInstance
  exact bijective_appTop_of_universallyClosed_of_geometricallyReduced_of_geometricallyConnected
    (K := B.residueField b) (p.fiberToSpecResidueField b)
end S_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
end FermatProofs
section

open AlgebraicGeometry CategoryTheory

universe u

theorem AlgebraicGeometry.bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
    {X B : Scheme.{u}} (p : X ⟶ B) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    [GeometricallyReduced p] [GeometricallyConnected p] (U : B.Opens) :
    Function.Bijective (p.app U) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected.solution
end
