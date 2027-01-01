import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.CohomologyVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.PullbackToKernel
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.AdditionPullbackOnKernel
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.TensorPullbackVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.SliceShearIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianGeometricallyIntegral
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianIntegralOverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.GroupObject
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_cechFinrank_eq_zero_of_forall_comp_mem_kernelPts_of_not_nonempty_pullback_iso_unit


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    {Y : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of k)) (j : Y ⟶ A) [IsClosedImmersion j] (hjf : j ≫ f = fY)
    (LY : RelativeGroupLaw k fY) (hY : AbelianSchemePropertyBundle k fY)
    (hj : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t fY),
      (LY.mul t P Q).1 ≫ j =
        (L.mul t ⟨P.1 ≫ j, by rw [Category.assoc, hjf, P.2]⟩ ⟨Q.1 ≫ j, by rw [Category.assoc, hjf, Q.2]⟩).1)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (hstab : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) fY,
      (⟨y.1 ≫ j, by rw [Category.assoc, hjf, y.2]⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) ∈ kernelPts f L 𝓛)
    (hne : ¬ Nonempty ((Scheme.Modules.pullback j).obj 𝓛 ≅ 𝟙_ Y.Modules))
    (𝒦 : A.OrderedAffineCover) (n : ℕ) :
    (OModulePresheaf.ofModules f 𝓛).cechFinrank 𝒦 n = 0 := by
  have : IsProper f := hA.proper
  have : IsProper fY := hY.proper
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace fY
  have : IsIntegral Y := hY.isIntegral_of_field
  have : GeometricallyIntegral fY := hY.geometricallyIntegral_of_commRing

  obtain ⟨𝔙⟩ := AlgebraicGeometry.Scheme.nonempty_orderedAffineCover_of_compactSpace Y

  have hPic : InPicZero fY LY ((Scheme.Modules.pullback j).obj 𝓛) :=
    AlgebraicGeometry.Polarisation.inPicZero_pullback_of_forall_comp_mem_kernelPts k f L fY j hjf LY hj 𝓛 h𝓛 hstab
  have hcY : LY.IsCommutative := fun t x y => LY.mul_comm_of_isProper_of_geometricallyIntegral t x y
  have hN0 := AlgebraicGeometry.Polarisation.H0_eq_bot_and_subsingleton_HSucc_of_inPicZero_of_not_iso_unit
    k fY LY hcY hY ((Scheme.Modules.pullback j).obj 𝓛) hPic hne 𝔙

  have hfin : (OModulePresheaf.ofModules fY (𝟙_ Y.Modules)).CechFinite 𝔙 :=
    AlgebraicGeometry.OModulePresheaf.cechFinite_ofModules_of_locallyTrivial fY (𝟙_ Y.Modules)
      (fun y => ⟨⊤, trivial, ⟨Scheme.Modules.pullbackUnitIso _⟩⟩) 𝔙
  have : Module.Finite k ((OModulePresheaf.ofModules fY (𝟙_ Y.Modules)).H0 𝔙) := hfin.1
  have hY0 : 0 < (OModulePresheaf.ofModules fY (𝟙_ Y.Modules)).cechFinrank 𝔙 0 := by
    obtain ⟨eH⟩ := AlgebraicGeometry.OModulePresheaf.nonempty_sections_top_equiv_H0_ofModules fY (𝟙_ Y.Modules) 𝔙
    have : Nonempty (⊤ : Y.Opens) := ⟨⟨(inferInstance : Nonempty Y).some, trivial⟩⟩
    have hnt : Nontrivial Γ((𝟙_ Y.Modules), (⊤ : Y.Opens)) := Scheme.component_nontrivial Y ⊤
    have : Nontrivial ((OModulePresheaf.ofModules fY (𝟙_ Y.Modules)).H0 𝔙) := eH.injective.nontrivial
    rw [OModulePresheaf.cechFinrank_zero]
    exact Module.finrank_pos

  obtain ⟨Φ, hΦ1, hΦ2⟩ := AlgebraicGeometry.Polarisation.exists_iso_hom_fst_eq_sliceAt_addMor k f L fY j hjf
  have hΦ : Φ.hom ≫ pullback.fst f fY ≫ f = pullback.fst f fY ≫ f := by
    rw [← Category.assoc, hΦ1, Category.assoc, addMor_over, ← Category.assoc]
    congr 1
    rw [sliceAt, pullback.lift_fst]
  obtain ⟨e⟩ := AlgebraicGeometry.Polarisation.nonempty_pullback_sliceAt_addMor_iso_tensor_of_forall_comp_mem_kernelPts
    k f L hA fY j hjf hY 𝓛 h𝓛 hstab
  have e' : Nonempty ((Scheme.Modules.pullback (Φ.hom ≫ pullback.fst f fY)).obj 𝓛 ≅
      (Scheme.Modules.pullback (pullback.fst f fY)).obj 𝓛 ⊗
        (Scheme.Modules.pullback (pullback.snd f fY)).obj ((Scheme.Modules.pullback j).obj 𝓛)) := by
    rw [hΦ1]; exact ⟨e⟩
  exact AlgebraicGeometry.OModulePresheaf.cechFinrank_eq_zero_of_iso_tensor_pullback_of_H0_eq_bot_of_subsingleton_HSucc
    f fY 𝓛 h𝓛 ((Scheme.Modules.pullback j).obj 𝓛) (h𝓛.pullback j) 𝔙 hN0 hY0 Φ hΦ e' 𝒦 n
end S_AlgebraicGeometry_Polarisation_cechFinrank_eq_zero_of_forall_comp_mem_kernelPts_of_not_nonempty_pullback_iso_unit
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.cechFinrank_eq_zero_of_forall_comp_mem_kernelPts_of_not_nonempty_pullback_iso_unit
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    {Y : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of k)) (j : Y ⟶ A) [IsClosedImmersion j] (hjf : j ≫ f = fY)
    (LY : RelativeGroupLaw k fY) (hY : AbelianSchemePropertyBundle k fY)
    (hj : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t fY),
      (LY.mul t P Q).1 ≫ j =
        (L.mul t ⟨P.1 ≫ j, by rw [Category.assoc, hjf, P.2]⟩ ⟨Q.1 ≫ j, by rw [Category.assoc, hjf, Q.2]⟩).1)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (hstab : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) fY,
      (⟨y.1 ≫ j, by rw [Category.assoc, hjf, y.2]⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) ∈ kernelPts f L 𝓛)
    (hne : ¬ Nonempty ((Scheme.Modules.pullback j).obj 𝓛 ≅ 𝟙_ Y.Modules))
    (𝒦 : A.OrderedAffineCover) (n : ℕ) :
    (OModulePresheaf.ofModules f 𝓛).cechFinrank 𝒦 n = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_cechFinrank_eq_zero_of_forall_comp_mem_kernelPts_of_not_nonempty_pullback_iso_unit.solution
end
