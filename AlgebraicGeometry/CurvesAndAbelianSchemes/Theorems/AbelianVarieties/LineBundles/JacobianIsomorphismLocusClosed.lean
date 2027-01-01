import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RigidifiedLineBundles.PicardTrivialLocusFinitePresentation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianRigidifiedLineBundleCriterion
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (𝓜 𝓝 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (h𝓝 : Scheme.Modules.IsInvertible 𝓝) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ Spec (CommRingCat.of S)), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (S' : Type) [CommRing S'] (φ : S →+* S') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of S')} (g : A' ⟶ A),
        IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)) →
        ((∃ y : Spec (CommRingCat.of S') ⟶ Z, y ≫ ι = Spec.map (CommRingCat.ofHom φ)) ↔
          LocIsoOnBase f' ((Scheme.Modules.pullback g).obj 𝓜) ((Scheme.Modules.pullback g).obj 𝓝))  := by
  obtain ⟨M, hM⟩ := GoodReductionJacobian.AbelianSchemePropertyBundle.exists_rigidifiedLineBundle_forall_locIsoOnBase_pullback_iff L hA 𝓜 𝓝 h𝓜 h𝓝
  obtain ⟨Z, ι, hι, hlfp, hZ⟩ :=
    AlgebraicGeometry.RelPicard.RigidifiedLineBundle.exists_isClosedImmersion_locallyOfFinitePresentation_forall_iff_of_locallyOfFinitePresentation
      L hA (𝟙 (Spec (CommRingCat.of S))) M
  refine ⟨Z, ι, hι, hlfp, fun S' _ φ A' f' g hg => ?_⟩
  rw [hM S' φ g hg]
  exact (hZ (Spec.map (CommRingCat.ofHom φ)) ⟨Spec.map (CommRingCat.ofHom φ), Category.comp_id _⟩).symm
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback
end FermatProofs
section


open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback
    {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (𝓜 𝓝 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (h𝓝 : Scheme.Modules.IsInvertible 𝓝) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ Spec (CommRingCat.of S)), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (S' : Type) [CommRing S'] (φ : S →+* S') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of S')} (g : A' ⟶ A),
        IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)) →
        ((∃ y : Spec (CommRingCat.of S') ⟶ Z, y ≫ ι = Spec.map (CommRingCat.ofHom φ)) ↔
          LocIsoOnBase f' ((Scheme.Modules.pullback g).obj 𝓜) ((Scheme.Modules.pullback g).obj 𝓝)) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback.solution
end
