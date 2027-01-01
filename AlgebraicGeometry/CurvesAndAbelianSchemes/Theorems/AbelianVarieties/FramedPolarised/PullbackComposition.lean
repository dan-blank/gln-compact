import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.AdaptedFrame
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChangeComposition
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.CompLocalSection

namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_comp


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem solution
    {g N n : ℕ} {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'')
    (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S')
    (X'' : FramedPolarisedAbelianScheme g N n S'')
    (h : FramedPolarisedAbelianScheme.IsPullback φ X X') (h' : FramedPolarisedAbelianScheme.IsPullback ψ X' X'') :
    FramedPolarisedAbelianScheme.IsPullback (ψ.comp φ) X X'' := by
  classical
  let a1 : Algebra S S' := φ.toAlgebra
  let a2 : Algebra S' S'' := ψ.toAlgebra
  let a3 : Algebra S S'' := (ψ.comp φ).toAlgebra
  have : IsScalarTower S S' S'' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨gA', hg', hhom', hP', ⟨pol'⟩, hι'⟩ := h
  obtain ⟨gA'', hg'', hhom'', hP'', ⟨pol''⟩, hι''⟩ := h'
  have hSpec : Spec.map (CommRingCat.ofHom (ψ.comp φ)) =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  have hg : CategoryTheory.IsPullback (gA'' ≫ gA') X''.f X.f (Spec.map (CommRingCat.ofHom (ψ.comp φ))) := by
    rw [hSpec]
    exact hg''.paste_horiz hg'
  refine ⟨gA'' ≫ gA', hg, ?_, ?_, ⟨?_⟩, ?_⟩
  ·
    intro T₀ t'' x y
    rw [← Category.assoc, hhom'' t'' x y, hhom' _ _ _]

    have hψ1 : 𝟙 T₀ ≫ ((t'' ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom φ)) =
        t'' ≫ Spec.map (CommRingCat.ofHom (ψ.comp φ)) := by
      rw [Category.id_comp, hSpec, Category.assoc]
    have key := fun (a b : SchemeHomOver ((t'' ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom φ)) X.f) =>
      congrArg Subtype.val (X.L.mul_natural _ _ (𝟙 T₀) hψ1 a b)
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, Category.id_comp] at key
    rw [key]
    congr 2
  ·
    intro i
    rw [← Category.assoc, hP'' i, Category.assoc, hP' i, ← Category.assoc, ← hSpec]
  ·
    exact ((Scheme.Modules.pullbackComp gA'' gA').app X.pol).symm ≪≫ (Scheme.Modules.pullback gA'').mapIso pol' ≪≫ pol''
  ·
    have hpb1 : CategoryTheory.IsPullback gA' (X'.frame.toProj ≫ ProjSpace.π S' N) (X.frame.toProj ≫ ProjSpace.π S N)
        (Spec.map (CommRingCat.ofHom (algebraMap S S'))) := by
      rw [X'.frame.toProj_π, X.frame.toProj_π]; exact hg'
    have hpb2 : CategoryTheory.IsPullback gA'' (X''.frame.toProj ≫ ProjSpace.π S'' N) (X'.frame.toProj ≫ ProjSpace.π S' N)
        (Spec.map (CommRingCat.ofHom (algebraMap S' S''))) := by
      rw [X''.frame.toProj_π, X'.frame.toProj_π]; exact hg''
    exact ((AlgebraicGeometry.ProjSpace.isPullback_comp_and_comp_eq_map_of_isScalarTower S' S'' X.frame.toProj
      X'.frame.toProj X''.frame.toProj gA' gA'' hpb1 hι'.symm hpb2 hι''.symm).2).symm
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_comp
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.isPullback_comp
    {g N n : ℕ} {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'')
    (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S')
    (X'' : FramedPolarisedAbelianScheme g N n S'')
    (h : FramedPolarisedAbelianScheme.IsPullback φ X X') (h' : FramedPolarisedAbelianScheme.IsPullback ψ X' X'') :
    FramedPolarisedAbelianScheme.IsPullback (ψ.comp φ) X X'' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_comp.solution
end
