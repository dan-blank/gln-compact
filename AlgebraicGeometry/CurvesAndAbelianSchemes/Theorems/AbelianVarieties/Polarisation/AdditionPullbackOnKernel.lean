import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.EulerCharacteristic
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RigidifiedLineBundles.PicardTrivialFromPoints
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffMumfordSliceTrivial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.MumfordBundleSymmetric
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.PullbackDualMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianCommutativity
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_sliceAt_addMor_iso_tensor_of_forall_comp_mem_kernelPts


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace SeesawSplit

variable {k : Type} [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f)

noncomputable def shuffleIso {X : Scheme.{0}} (A B C D : X.Modules) :
    (A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ C) ⊗ (B ⊗ D) :=
  α_ A B (C ⊗ D) ≪≫ whiskerLeftIso A ((α_ B C D).symm ≪≫ whiskerRightIso (β_ B C) D ≪≫ α_ C B D) ≪≫
    (α_ A C (B ⊗ D)).symm

theorem nonempty_dual_tensor_iso_unit {X : Scheme.{0}} {P : X.Modules} (hP : Scheme.Modules.IsInvertible P) :
    Nonempty (Scheme.Modules.dual P ⊗ P ≅ 𝟙_ X.Modules) := by
  obtain ⟨u⟩ := hP.dual_monoidalV2.2
  exact ⟨β_ _ _ ≪≫ u⟩

theorem nonempty_iso_tensor_of_tensor_duals_iso_unit {X : Scheme.{0}} {M P Q : X.Modules}
    (hP : Scheme.Modules.IsInvertible P) (hQ : Scheme.Modules.IsInvertible Q)
    (e : M ⊗ (Scheme.Modules.dual P ⊗ Scheme.Modules.dual Q) ≅ 𝟙_ X.Modules) : Nonempty (M ≅ P ⊗ Q) := by
  obtain ⟨uP⟩ := nonempty_dual_tensor_iso_unit hP
  obtain ⟨uQ⟩ := nonempty_dual_tensor_iso_unit hQ
  let D := Scheme.Modules.dual P ⊗ Scheme.Modules.dual Q
  have c : D ⊗ (P ⊗ Q) ≅ 𝟙_ X.Modules := shuffleIso _ _ P Q ≪≫ tensorIso uP uQ ≪≫ λ_ _
  exact ⟨(ρ_ M).symm ≪≫ whiskerLeftIso M c.symm ≪≫ (α_ M D (P ⊗ Q)).symm ≪≫ whiskerRightIso e (P ⊗ Q) ≪≫ λ_ _⟩

theorem isInvertible_mumfordBundle {𝓛 : A.Modules} (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    Scheme.Modules.IsInvertible (mumfordBundle f L 𝓛) :=
  (h𝓛.pullback _).tensor_monoidalV2 ((h𝓛.dual_monoidalV2.1.pullback _).tensor_monoidalV2 (h𝓛.dual_monoidalV2.1.pullback _))

theorem baseChangeSnd_comp_sliceAt {Y : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of k)) (j : Y ⟶ A) (hjf : j ≫ f = fY)
    (τ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) fY) :
    baseChangeSnd f τ ≫ sliceAt f (⟨j, hjf⟩ : SchemeHomOver fY f) =
      sliceAt f (⟨τ.1 ≫ j, by rw [Category.assoc, hjf, τ.2]⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) := by
  unfold baseChangeSnd sliceAt
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, Category.comp_id]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]

theorem lift_id_comp_sliceAt (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    pullback.lift (𝟙 A) f (by rw [Category.id_comp, Category.comp_id]) ≫ sliceAt f ε =
      pullback.lift (𝟙 A) (f ≫ ε.1) (by rw [Category.id_comp, Category.assoc, ε.2, Category.comp_id]) := by
  unfold sliceAt
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]

theorem lift_comp_symmetry (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    pullback.lift (𝟙 A) (f ≫ ε.1) (by rw [Category.id_comp, Category.assoc, ε.2, Category.comp_id]) ≫ (pullbackSymmetry f f).hom =
      pullback.lift (f ≫ ε.1) (𝟙 A) (by rw [Category.id_comp, Category.assoc, ε.2, Category.comp_id]) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd, pullback.lift_fst]
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst, pullback.lift_snd]

theorem rigSection_comp_sliceAt {Y : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of k)) (j : Y ⟶ A) (hjf : j ≫ f = fY)
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    rigSection f fY ε ≫ sliceAt f (⟨j, hjf⟩ : SchemeHomOver fY f) =
      j ≫ pullback.lift (f ≫ ε.1) (𝟙 A) (by rw [Category.id_comp, Category.assoc, ε.2, Category.comp_id]) := by
  unfold rigSection sliceAt
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst]
    rw [← Category.assoc, hjf]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp, Category.comp_id]

end SeesawSplit

open SeesawSplit in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    {Y : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of k)) (j : Y ⟶ A) [IsClosedImmersion j] (hjf : j ≫ f = fY)
    (hY : AbelianSchemePropertyBundle k fY)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (hstab : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) fY,
      (⟨y.1 ≫ j, by rw [Category.assoc, hjf, y.2]⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) ∈ kernelPts f L 𝓛) :
    Nonempty ((Scheme.Modules.pullback (sliceAt f (⟨j, hjf⟩ : SchemeHomOver fY f) ≫ addMor f L)).obj 𝓛 ≅
      (Scheme.Modules.pullback (pullback.fst f fY)).obj 𝓛 ⊗
        (Scheme.Modules.pullback (pullback.snd f fY)).obj ((Scheme.Modules.pullback j).obj 𝓛)) := by
  have hc : L.IsCommutative := hA.isCommutative L
  have : IsProper f := hA.proper
  have : Smooth fY := hY.smooth
  have : GeometricallyIntegral f := hA.geometricallyIntegral
  have : Nonempty ↥A := ⟨(L.one (𝟙 _)).1.base (IsLocalRing.closedPoint k)⟩
  have : IsIntegral A := GeometricallyIntegral.isIntegral_of_subsingleton f
  have : GeometricallyIntegral fY := hY.geometricallyIntegral
  have : Nonempty ↥Y := ⟨((hY.hasGroupLaw.some).one (𝟙 _)).1.base (IsLocalRing.closedPoint k)⟩
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton fY

  let s : pullback f fY ⟶ pullback f f := sliceAt f (⟨j, hjf⟩ : SchemeHomOver fY f)
  let Λ := mumfordBundle f L 𝓛
  let N := (Scheme.Modules.pullback s).obj Λ
  have hΛ : Scheme.Modules.IsInvertible Λ := isInvertible_mumfordBundle f L h𝓛
  have hN : Scheme.Modules.IsInvertible N := hΛ.pullback s
  let ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := L.one (𝟙 _)

  have hε : ε ∈ kernelPts f L 𝓛 := L.isInStabilizer_one 𝓛 (𝟙 _)
  obtain ⟨e₁⟩ := (mem_kernelPts_iff_nonempty_pullback_sliceAt_mumfordBundle_iso_unit k f L 𝓛 h𝓛 ε).mp hε
  obtain ⟨esym⟩ := nonempty_pullback_pullbackSymmetry_mumfordBundle_iso k f L hc 𝓛
  have e₂ : (Scheme.Modules.pullback (pullback.lift (f ≫ ε.1) (𝟙 A)
      (by rw [Category.id_comp, Category.assoc, ε.2, Category.comp_id]))).obj Λ ≅ 𝟙_ A.Modules := by
    refine (Scheme.Modules.pullbackCongr (lift_comp_symmetry f ε).symm).app Λ ≪≫
      ((Scheme.Modules.pullbackComp _ _).app Λ).symm ≪≫
      (Scheme.Modules.pullback _).mapIso esym ≪≫
      (Scheme.Modules.pullbackCongr (lift_id_comp_sliceAt f ε).symm).app Λ ≪≫
      ((Scheme.Modules.pullbackComp _ _).app Λ).symm ≪≫
      (Scheme.Modules.pullback _).mapIso e₁ ≪≫ Scheme.Modules.pullbackTensorUnitObjIso _

  let M : RigidifiedLineBundle f ε fY :=
    { L := N
      isInvertible := hN
      rigidified := ⟨(Scheme.Modules.pullbackComp _ _).app Λ ≪≫
        (Scheme.Modules.pullbackCongr (rigSection_comp_sliceAt f fY j hjf ε)).app Λ ≪≫
        ((Scheme.Modules.pullbackComp _ _).app Λ).symm ≪≫ (Scheme.Modules.pullback j).mapIso e₂ ≪≫
        Scheme.Modules.pullbackTensorUnitObjIso j⟩ }

  have hM : ∀ τ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) fY,
      Nonempty ((M.pullbackAlong τ).L ≅ SheafOfModules.unit (Limits.pullback f (𝟙 (Spec (CommRingCat.of k)))).ringCatSheaf) := by
    intro τ
    obtain ⟨eτ⟩ := (mem_kernelPts_iff_nonempty_pullback_sliceAt_mumfordBundle_iso_unit k f L 𝓛 h𝓛 _).mp (hstab τ)
    exact ⟨(Scheme.Modules.pullbackComp _ _).app Λ ≪≫
      (Scheme.Modules.pullbackCongr (baseChangeSnd_comp_sliceAt f fY j hjf τ)).app Λ ≪≫ eτ⟩

  obtain ⟨eN⟩ := RigidifiedLineBundle.nonempty_iso_unit_of_forall_pullbackAlong_point k f ε fY M hM

  have hs1 : s ≫ pullback.fst f f = pullback.fst f fY := pullback.lift_fst _ _ _
  have hs2 : s ≫ pullback.snd f f = pullback.snd f fY ≫ j := pullback.lift_snd _ _ _
  obtain ⟨d1⟩ := h𝓛.pullback_dual_monoidalV2 (pullback.fst f fY)
  obtain ⟨d2⟩ := h𝓛.pullback_dual_monoidalV2 (pullback.snd f fY ≫ j)
  let P := (Scheme.Modules.pullback (pullback.fst f fY)).obj 𝓛
  let Q' := (Scheme.Modules.pullback (pullback.snd f fY ≫ j)).obj 𝓛
  have hP : Scheme.Modules.IsInvertible P := h𝓛.pullback _
  have hQ' : Scheme.Modules.IsInvertible Q' := h𝓛.pullback _
  have e0 : N ≅ (Scheme.Modules.pullback (s ≫ addMor f L)).obj 𝓛 ⊗ (Scheme.Modules.dual P ⊗ Scheme.Modules.dual Q') :=
    Scheme.Modules.pullbackTensorObjIso s _ _ ≪≫
      tensorIso ((Scheme.Modules.pullbackComp s (addMor f L)).app 𝓛)
        (Scheme.Modules.pullbackTensorObjIso s _ _ ≪≫
          tensorIso
            ((Scheme.Modules.pullbackComp s (pullback.fst f f)).app _ ≪≫
              (Scheme.Modules.pullbackCongr hs1).app _ ≪≫ d1)
            ((Scheme.Modules.pullbackComp s (pullback.snd f f)).app _ ≪≫
              (Scheme.Modules.pullbackCongr hs2).app _ ≪≫ d2))
  obtain ⟨e1⟩ := nonempty_iso_tensor_of_tensor_duals_iso_unit hP hQ' (e0.symm ≪≫ eN)
  exact ⟨e1 ≪≫ whiskerLeftIso P ((Scheme.Modules.pullbackComp (pullback.snd f fY) j).app 𝓛).symm⟩
end S_AlgebraicGeometry_Polarisation_nonempty_pullback_sliceAt_addMor_iso_tensor_of_forall_comp_mem_kernelPts
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.nonempty_pullback_sliceAt_addMor_iso_tensor_of_forall_comp_mem_kernelPts
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    {Y : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of k)) (j : Y ⟶ A) [IsClosedImmersion j] (hjf : j ≫ f = fY)
    (hY : AbelianSchemePropertyBundle k fY)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (hstab : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) fY,
      (⟨y.1 ≫ j, by rw [Category.assoc, hjf, y.2]⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) ∈ kernelPts f L 𝓛) :
    Nonempty ((Scheme.Modules.pullback (sliceAt f (⟨j, hjf⟩ : SchemeHomOver fY f) ≫ addMor f L)).obj 𝓛 ≅
      (Scheme.Modules.pullback (pullback.fst f fY)).obj 𝓛 ⊗
        (Scheme.Modules.pullback (pullback.snd f fY)).obj ((Scheme.Modules.pullback j).obj 𝓛)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_sliceAt_addMor_iso_tensor_of_forall_comp_mem_kernelPts.solution
end
