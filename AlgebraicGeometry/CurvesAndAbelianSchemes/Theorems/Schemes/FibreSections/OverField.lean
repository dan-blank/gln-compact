import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.GlobalSectionsEquivH0
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.FinrankIsoPullback
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_id_eq_finrank_sections


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OrderedAffineCoverExistence

theorem nonempty_orderedAffineCover (X : Scheme.{u}) [CompactSpace X] : Nonempty X.OrderedAffineCover := by
  classical
  let 𝒱 := X.affineCover.finiteSubcover
  let : LinearOrder 𝒱.I₀ := LinearOrder.lift' (Fintype.equivFin 𝒱.I₀) (Fintype.equivFin 𝒱.I₀).injective
  exact ⟨Scheme.OrderedAffineCover.mk (ι := 𝒱.I₀) (U := fun j => (𝒱.f j).opensRange)
    (isAffineOpen := fun j => isAffineOpen_opensRange (𝒱.f j)) (iSup_eq_top := 𝒱.iSup_opensRange)⟩

end OrderedAffineCoverExistence

open OrderedAffineCoverExistence _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover in
theorem solution
    (k : Type u) [Field k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    Scheme.Modules.geomFibreH0Finrank f M k (RingHom.id k) =
      (letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom f M ⊤; Module.finrank k Γ(M, ⊤)) := by
  have hι : Spec.map (CommRingCat.ofHom (RingHom.id k)) = 𝟙 (Spec (CommRingCat.of k)) := by
    rw [CommRingCat.ofHom_id]; exact Spec.map_id _
  have : IsIso (Spec.map (CommRingCat.ofHom (RingHom.id k))) := by rw [hι]; infer_instance
  have : IsIso (pullback.fst f (Spec.map (CommRingCat.ofHom (RingHom.id k)))) := inferInstance
  have hpf : pullback.fst f (Spec.map (CommRingCat.ofHom (RingHom.id k))) ≫ f =
      pullback.snd f (Spec.map (CommRingCat.ofHom (RingHom.id k))) := by
    rw [pullback.condition, hι, Category.comp_id]
  have : CompactSpace ↑A := QuasiCompact.compactSpace_of_compactSpace f
  have : CompactSpace ↑(pullback f (Spec.map (CommRingCat.ofHom (RingHom.id k)))) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f (Spec.map (CommRingCat.ofHom (RingHom.id k))))
  obtain ⟨𝒰⟩ := nonempty_orderedAffineCover A
  obtain ⟨𝒰₀⟩ := nonempty_orderedAffineCover (pullback f (Spec.map (CommRingCat.ofHom (RingHom.id k))))
  change (letI := (moduleSectionsOfHom (pullback.snd f (Spec.map (CommRingCat.ofHom (RingHom.id k))))
      ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (RingHom.id k))))).obj M) ⊤);
    Module.finrank k Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (RingHom.id k))))).obj M, ⊤)) = _
  let i0 := moduleSectionsOfHom (pullback.snd f (Spec.map (CommRingCat.ofHom (RingHom.id k))))
      ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (RingHom.id k))))).obj M) ⊤
  let i1 := moduleSectionsOfHom f M ⊤
  obtain ⟨e₀⟩ := OModulePresheaf.nonempty_sections_top_equiv_H0_ofModules
    (pullback.snd f (Spec.map (CommRingCat.ofHom (RingHom.id k))))
    ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (RingHom.id k))))).obj M) 𝒰₀
  obtain ⟨e₁⟩ := OModulePresheaf.nonempty_sections_top_equiv_H0_ofModules f M 𝒰
  have h := OModulePresheaf.cechFinrank_ofModules_pullback_eq_of_isIso f
    (pullback.fst f (Spec.map (CommRingCat.ofHom (RingHom.id k)))) M hM 𝒰₀ 𝒰 0
  rw [hpf, OModulePresheaf.cechFinrank_zero, OModulePresheaf.cechFinrank_zero] at h
  exact e₀.finrank_eq.trans (h.trans e₁.finrank_eq.symm)
end S_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_id_eq_finrank_sections
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections
    (k : Type u) [Field k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    Scheme.Modules.geomFibreH0Finrank f M k (RingHom.id k) =
      (letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom f M ⊤; Module.finrank k Γ(M, ⊤)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_id_eq_finrank_sections.solution
end
