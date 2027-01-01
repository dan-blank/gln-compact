import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RiemannForm
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationType
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.StabilizerIffSliceTrivial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverField
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed


p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm CategoryTheory.MonoidalCategory"

namespace KernelTranslationCriterion

theorem nonempty_iso_of_nonempty_pullback_iso {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (M M' : Y.Modules)
    (h : Nonempty ((Scheme.Modules.pullback e).obj M ≅ (Scheme.Modules.pullback e).obj M')) : Nonempty (M ≅ M') := by
  obtain ⟨φ⟩ := h
  have hid : inv e ≫ e = 𝟙 Y := IsIso.inv_hom_id e

  let c : ∀ N : Y.Modules, N ≅ (Scheme.Modules.pullback (inv e)).obj ((Scheme.Modules.pullback e).obj N) := fun N =>
    ((Scheme.Modules.pullbackId Y).app N).symm ≪≫ ((Scheme.Modules.pullbackCongr hid).app N).symm ≪≫
      ((Scheme.Modules.pullbackComp (inv e) e).app N).symm
  exact ⟨c M ≪≫ (Scheme.Modules.pullback (inv e)).mapIso φ ≪≫ (c M').symm⟩

end KernelTranslationCriterion

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (y : L.AlgPoints hc k) :
    Polarisation.MemKernel f L 𝓛 (Spec.map (CommRingCat.ofHom (algebraMap k k))) (RelativeGroupLaw.AlgPoints.toPoint y) ↔
      Nonempty ((Scheme.Modules.pullback (RiemannForm.translation f L (RelativeGroupLaw.AlgPoints.toPoint y))).obj 𝓛 ≅ 𝓛) := by
  set t : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k)) with ht
  set x : SchemeHomOver t f := RelativeGroupLaw.AlgPoints.toPoint y with hx
  have ht1 : t = 𝟙 _ := RiemannForm.specMap_algebraMap_self
  have : IsIso t := by rw [ht1]; infer_instance

  have h1 : Polarisation.MemKernel f L 𝓛 t x ↔ L.IsInStabilizer 𝓛 t x :=
    (AlgebraicGeometry.Polarisation.isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit k f L 𝓛 h𝓛 k t x).symm
  have h2 : L.IsInStabilizer 𝓛 t x ↔
      Nonempty ((Scheme.Modules.pullback (L.mulRight t x)).obj 𝓛 ≅ (Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) :=
    AlgebraicGeometry.Polarisation.locIsoOnBase_iff_nonempty_iso_of_field (pullback.snd f t) _ _
  rw [h1, h2]

  have h3 : L.mulRight t x = pullback.fst f t ≫ RiemannForm.translation f L x := by
    have nat := L.mul_natural f (pullback.snd f t ≫ t) (pullback.fst f t) pullback.condition
      RelativeGroupLaw.idPoint (constPt f x)
    have hP : schemeHomOverComp (pullback.fst f t) pullback.condition RelativeGroupLaw.idPoint = L.fstPoint t :=
      Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, RelativeGroupLaw.fstPoint_coe]; exact Category.comp_id _)
    have hQ : schemeHomOverComp (pullback.fst f t) pullback.condition (constPt f x) = L.sndPoint t x := by
      apply Subtype.ext
      rw [GoodReductionJacobian.schemeHomOverComp_coe, RelativeGroupLaw.sndPoint_coe]
      change pullback.fst f t ≫ (f ≫ x.1) = pullback.snd f t ≫ x.1
      rw [← Category.assoc, pullback.condition, Category.assoc, congrArg (· ≫ x.1) ht1, Category.id_comp]
    rw [hP, hQ] at nat
    have h4 := congrArg Subtype.val nat
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h4
    exact h4.symm

  have c3 : (Scheme.Modules.pullback (L.mulRight t x)).obj 𝓛 ≅
      (Scheme.Modules.pullback (pullback.fst f t)).obj
        ((Scheme.Modules.pullback (RiemannForm.translation f L x)).obj 𝓛) :=
    (Scheme.Modules.pullbackCongr h3).app 𝓛 ≪≫
      ((Scheme.Modules.pullbackComp (pullback.fst f t) (RiemannForm.translation f L x)).app 𝓛).symm
  constructor
  · rintro ⟨φ⟩
    exact KernelTranslationCriterion.nonempty_iso_of_nonempty_pullback_iso (pullback.fst f t) _ _ ⟨c3.symm ≪≫ φ⟩
  · rintro ⟨ψ⟩
    exact ⟨c3 ≪≫ (Scheme.Modules.pullback (pullback.fst f t)).mapIso ψ⟩
end S_AlgebraicGeometry_Polarisation_memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed
end FermatProofs
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm MonoidalCategory

theorem AlgebraicGeometry.Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (y : L.AlgPoints hc k) :
    Polarisation.MemKernel f L 𝓛 (Spec.map (CommRingCat.ofHom (algebraMap k k))) (RelativeGroupLaw.AlgPoints.toPoint y) ↔
      Nonempty ((Scheme.Modules.pullback (RiemannForm.translation f L (RelativeGroupLaw.AlgPoints.toPoint y))).obj 𝓛 ≅ 𝓛) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed.solution
end
