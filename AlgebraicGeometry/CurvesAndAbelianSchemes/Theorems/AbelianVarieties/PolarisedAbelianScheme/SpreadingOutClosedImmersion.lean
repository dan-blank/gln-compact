import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.SpreadingOutProjPresentation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.ClosedImmersionQuasiCompactModel
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianDescentToFinitelyGeneratedSubalgebra
section
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra
attribute [-instance] TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II
attribute [-instance] DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal
attribute [-instance] AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc
attribute [-simp] AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec
attribute [-simp] TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec
attribute [-simp] DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw CerednikDrinfeld.QM AlgebraicGeometry.PolarisedAbelianScheme

attribute [local instance] MvPolynomial.gradedAlgebra

namespace NoetherianApproxBaseChange

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R']
variable (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

section Endo

variable (φ : A ⟶ A) (hφ : φ ≫ f = f)

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_comp_eq_comp_of_isIso.NoetherianApproxBaseChange (baseChangeEndo)
@[reassoc (attr := simp)]
theorem baseChangeEndo_fst₂ : baseChangeEndo ι φ hφ ≫ pullback.fst f ι = pullback.fst f ι ≫ φ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem baseChangeEndo_snd₂ : baseChangeEndo ι φ hφ ≫ pullback.snd f ι = pullback.snd f ι :=
  pullback.lift_snd _ _ _

end Endo

section Comparison

variable {S : Type u} [CommRing S] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of S))
variable (j : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) (j' : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R'))
variable (hj : j' ≫ ι = j) (g : X ⟶ A) (hg : IsPullback g p f j)

open FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_pullback_iso.NoetherianApproxBaseChange (baseChangeComparison)
@[reassoc (attr := simp)]
theorem baseChangeComparison_fst : baseChangeComparison ι p j j' hj g hg ≫ pullback.fst f ι = g :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem baseChangeComparison_snd : baseChangeComparison ι p j j' hj g hg ≫ pullback.snd f ι = p ≫ j' :=
  pullback.lift_snd _ _ _

end Comparison

end NoetherianApproxBaseChange

namespace FinitelyGeneratedStages

variable {A₀ : Type} [CommRing A₀] {A : Type} [CommRing A] [Algebra A₀ A] (B : Subalgebra A₀ A)

attribute [local simp] FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.FinitelyGeneratedStages.φ_apply

attribute [local simp] FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.FinitelyGeneratedStages.g_apply

attribute [local instance] FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.FinitelyGeneratedStages.instDirectedSystemIdxGCoeRingHomφ

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.FinitelyGeneratedStages (Idx)
private def _root_.FinitelyGeneratedStages.sup (i j : Idx B) : Idx B := ⟨i.1 ⊔ j.1, i.2.1.sup j.2.1, le_sup_of_le_left i.2.2⟩

p2m_export "FinitelyGeneratedStages" "sup"
scoped instance : IsDirected (Idx B) (· ≤ ·) :=
  ⟨fun i j => ⟨sup B i j, (le_sup_left : i.1 ≤ i.1 ⊔ j.1), (le_sup_right : j.1 ≤ i.1 ⊔ j.1)⟩⟩

theorem nonempty (hB : B.FG) : Nonempty (Idx B) := ⟨⟨B, hB, le_rfl⟩⟩

end FinitelyGeneratedStages
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso.FinitelyGeneratedStages"

namespace SpreadingOutBaseChange

open NoetherianApproxBaseChange

p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso.FinitelyGeneratedStages"

theorem nonempty_pullback_iso {X P P' : Scheme.{u}} (e : X ≅ P) (cX : P ⟶ P') (gA : X ⟶ P')
    (hgA : gA = e.hom ≫ cX) (M' : P'.Modules) (N : X.Modules)
    (h : Nonempty ((Scheme.Modules.pullback cX).obj M' ≅ (Scheme.Modules.pullback e.inv).obj N)) :
    Nonempty ((Scheme.Modules.pullback gA).obj M' ≅ N) := by
  obtain ⟨e₁⟩ := h
  exact ⟨(Scheme.Modules.pullbackCongr hgA).app M' ≪≫ ((Scheme.Modules.pullbackComp e.hom cX).app M').symm ≪≫
    (Scheme.Modules.pullback e.hom).mapIso e₁ ≪≫ (Scheme.Modules.pullbackComp e.hom e.inv).app N ≪≫
    (Scheme.Modules.pullbackCongr e.hom_inv_id).app N ≪≫ (Scheme.Modules.pullbackId X).app N⟩

end SpreadingOutBaseChange
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso.SpreadingOutBaseChange"

namespace SpreadingOutBaseChange

open NoetherianApproxBaseChange

section PolLocal

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R']
variable (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
variable {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))

attribute [local simp] FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.SpreadingOutBaseChange.baseChangeHomOver_coe
open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.SpreadingOutBaseChange (baseChangeHomOver baseChangeHomOver_coe)
theorem polarisation_local_iso_baseChange (M : A.Modules) (σ : SchemeHomOver f f)
    (polarization_condition : ∀ s : ↥(Spec (CommRingCat.of R)), ∃ U : (Spec (CommRingCat.of R)).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback σ.1).obj M) ≅
        (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M))
    (s' : ↥(Spec (CommRingCat.of R'))) :
    ∃ U' : (Spec (CommRingCat.of R')).Opens, s' ∈ U' ∧
      Nonempty ((Scheme.Modules.pullback ((baseChangeStr ι f) ⁻¹ᵁ U').ι).obj
          ((Scheme.Modules.pullback (baseChangeHomOver ι σ).1).obj ((Scheme.Modules.pullback (pullback.fst f ι)).obj M)) ≅
        (Scheme.Modules.pullback ((baseChangeStr ι f) ⁻¹ᵁ U').ι).obj
          ((Scheme.Modules.pullback (pullback.fst f ι)).obj M)) := by
  obtain ⟨U, hsU, ⟨e⟩⟩ := polarization_condition (ι.base s')
  refine ⟨ι ⁻¹ᵁ U, hsU, ⟨?_⟩⟩

  set V : (pullback f ι).Opens := (baseChangeStr ι f) ⁻¹ᵁ (ι ⁻¹ᵁ U) with hV
  have hrange : Set.range (V.ι ≫ pullback.fst f ι).base ⊆ Set.range (f ⁻¹ᵁ U).ι.base := by
    rintro _ ⟨v, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hv : V.ι.base v ∈ V := by rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]; exact ⟨v, rfl⟩
    change (pullback.snd f ι ≫ ι).base (V.ι.base v) ∈ U at hv
    rw [← pullback.condition] at hv
    exact hv
  set ρ' : (V : Scheme.{u}) ⟶ (f ⁻¹ᵁ U : Scheme.{u}) := IsOpenImmersion.lift (f ⁻¹ᵁ U).ι (V.ι ≫ pullback.fst f ι) hrange
    with hρ'
  have fac : ρ' ≫ (f ⁻¹ᵁ U).ι = V.ι ≫ pullback.fst f ι := IsOpenImmersion.lift_fac _ _ _
  have fac2 : V.ι ≫ (baseChangeHomOver ι σ).1 ≫ pullback.fst f ι = ρ' ≫ (f ⁻¹ᵁ U).ι ≫ σ.1 := by
    rw [baseChangeHomOver_coe, baseChangeEndo_fst₂, ← Category.assoc, ← fac, Category.assoc]

  have e1 : (Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pullback (pullback.fst f ι)).obj M) ≅
      (Scheme.Modules.pullback ρ').obj ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M) :=
    (Scheme.Modules.pullbackComp V.ι (pullback.fst f ι)).app M ≪≫
      (Scheme.Modules.pullbackCongr fac.symm).app M ≪≫
      ((Scheme.Modules.pullbackComp ρ' (f ⁻¹ᵁ U).ι).app M).symm

  have e2 : (Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pullback (baseChangeHomOver ι σ).1).obj
        ((Scheme.Modules.pullback (pullback.fst f ι)).obj M)) ≅
      (Scheme.Modules.pullback ρ').obj ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj
        ((Scheme.Modules.pullback σ.1).obj M)) :=
    (Scheme.Modules.pullback V.ι).mapIso ((Scheme.Modules.pullbackComp (baseChangeHomOver ι σ).1 (pullback.fst f ι)).app M) ≪≫
      (Scheme.Modules.pullbackComp V.ι ((baseChangeHomOver ι σ).1 ≫ pullback.fst f ι)).app M ≪≫
      (Scheme.Modules.pullbackCongr fac2).app M ≪≫
      ((Scheme.Modules.pullbackComp ρ' ((f ⁻¹ᵁ U).ι ≫ σ.1)).app M).symm ≪≫
      (Scheme.Modules.pullback ρ').mapIso (((Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι σ.1).app M).symm)
  exact e2 ≪≫ (Scheme.Modules.pullback ρ').mapIso e ≪≫ e1.symm

end PolLocal
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso.SpreadingOutBaseChange"

section Package

variable {R : Type} [CommRing R] {R' : Type} [CommRing R'] {S : Type} [CommRing S]
variable (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
variable (j : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) (j' : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R'))
variable (hj : j' ≫ ι = j)
variable {A₀ : Scheme.{0}} {f₀ : A₀ ⟶ Spec (CommRingCat.of R)} (L₀ : RelativeGroupLaw R f₀)
variable {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of S)} (LX : RelativeGroupLaw S p)
  (σX : SchemeHomOver p p) (pol : X.Modules)

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_comp_eq_comp_of_isIso.NoetherianApproxBaseChange (comp_baseChangeComparison_eq_baseChangeComparison_comp_baseChangeEndo)
open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.SpreadingOutBaseChange (baseChangeHomOver isIso_baseChangeEndo schemeHomOverComp_baseChangeHomOver_mul)
open FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_pullback_iso.NoetherianApproxBaseChange (abelianSchemePropertyBundle_baseChange₃ baseChangeComparison geometricallyConnected_baseChangeStr isPullback_baseChangeComparison mul_coe_comp_baseChangeComparison)
theorem abelianSchemeData_of_isPullback (hb : AbelianSchemePropertyBundle R f₀) (hgc : GeometricallyConnected f₀)
    (M₀ : A₀.Modules) (hM : Scheme.Modules.IsInvertible M₀)
    (σ₀ : SchemeHomOver f₀ f₀) (hσiso : IsIso σ₀.1)
    (hσ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f₀),
      NeronModelInfra.schemeHomOverComp (L₀.mul t x y) σ₀ =
        L₀.mul t (NeronModelInfra.schemeHomOverComp x σ₀) (NeronModelInfra.schemeHomOverComp y σ₀))
    (polarization_condition : ∀ s : ↥(Spec (CommRingCat.of R)), ∃ U : (Spec (CommRingCat.of R)).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (f₀ ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback σ₀.1).obj M₀) ≅
        (Scheme.Modules.pullback (f₀ ⁻¹ᵁ U).ι).obj M₀))
    (gA : X ⟶ A₀) (hg : IsPullback gA p f₀ j)
    (hmulc : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t p),
      (LX.mul t x y).1 ≫ gA =
        (L₀.mul (t ≫ j) ⟨x.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, y.2]⟩).1)
    (hpoliso : Nonempty ((Scheme.Modules.pullback gA).obj M₀ ≅ pol))
    (hσc : σX.1 ≫ gA = gA ≫ σ₀.1) :
    ∃ (_ : AbelianSchemePropertyBundle R' (baseChangeStr ι f₀))
      (_ : GeometricallyConnected (baseChangeStr ι f₀))
      (_ : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (pullback.fst f₀ ι)).obj M₀))
      (_ : IsIso (baseChangeHomOver ι σ₀).1)
      (_ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R')) (x y : SchemeHomOver t (baseChangeStr ι f₀)),
        NeronModelInfra.schemeHomOverComp ((L₀.baseChange ι).mul t x y) (baseChangeHomOver ι σ₀) =
          (L₀.baseChange ι).mul t (NeronModelInfra.schemeHomOverComp x (baseChangeHomOver ι σ₀))
            (NeronModelInfra.schemeHomOverComp y (baseChangeHomOver ι σ₀)))
      (_ : ∀ s : ↥(Spec (CommRingCat.of R')), ∃ U : (Spec (CommRingCat.of R')).Opens, s ∈ U ∧
        Nonempty ((Scheme.Modules.pullback ((baseChangeStr ι f₀) ⁻¹ᵁ U).ι).obj
            ((Scheme.Modules.pullback (baseChangeHomOver ι σ₀).1).obj ((Scheme.Modules.pullback (pullback.fst f₀ ι)).obj M₀)) ≅
          (Scheme.Modules.pullback ((baseChangeStr ι f₀) ⁻¹ᵁ U).ι).obj
            ((Scheme.Modules.pullback (pullback.fst f₀ ι)).obj M₀)))
      (hg' : IsPullback (baseChangeComparison ι p j j' hj gA hg) p (baseChangeStr ι f₀) j'),
      (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t p),
        (LX.mul t x y).1 ≫ baseChangeComparison ι p j j' hj gA hg =
          ((L₀.baseChange ι).mul (t ≫ j')
            ⟨x.1 ≫ baseChangeComparison ι p j j' hj gA hg, by rw [Category.assoc, hg'.w, ← Category.assoc, x.2]⟩
            ⟨y.1 ≫ baseChangeComparison ι p j j' hj gA hg, by rw [Category.assoc, hg'.w, ← Category.assoc, y.2]⟩).1) ∧
      Nonempty ((Scheme.Modules.pullback (baseChangeComparison ι p j j' hj gA hg)).obj
          ((Scheme.Modules.pullback (pullback.fst f₀ ι)).obj M₀) ≅ pol) ∧
      σX.1 ≫ baseChangeComparison ι p j j' hj gA hg = baseChangeComparison ι p j j' hj gA hg ≫ (baseChangeHomOver ι σ₀).1 := by
  have := hgc
  have := hσiso
  obtain ⟨epol⟩ := hpoliso
  refine ⟨abelianSchemePropertyBundle_baseChange₃ ι hb (L₀.baseChange ι), geometricallyConnected_baseChangeStr ι,
    hM.pullback _, isIso_baseChangeEndo ι σ₀.1 σ₀.2, fun t x y => schemeHomOverComp_baseChangeHomOver_mul ι L₀ σ₀ hσ t x y,
    polarisation_local_iso_baseChange ι f₀ M₀ σ₀ polarization_condition, isPullback_baseChangeComparison ι p j j' hj gA hg,
    fun t x y => mul_coe_comp_baseChangeComparison ι p j j' hj gA hg LX L₀ hmulc t x y, ⟨?_⟩,
    comp_baseChangeComparison_eq_baseChangeComparison_comp_baseChangeEndo ι p j j' hj gA hg σ₀.1 σ₀.2 σX.1 σX.2 hσc⟩
  exact (Scheme.Modules.pullbackComp (baseChangeComparison ι p j j' hj gA hg) (pullback.fst f₀ ι)).app M₀ ≪≫
    (Scheme.Modules.pullbackCongr (baseChangeComparison_fst ι p j j' hj gA hg)).app M₀ ≪≫ epol

end Package
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso.SpreadingOutBaseChange"

end SpreadingOutBaseChange
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso.SpreadingOutBaseChange"

namespace SpreadTop20

open NoetherianApproxBaseChange SpreadingOutBaseChange

theorem specMap_val_comp' (L : Type) [CommRing L] (T : Subalgebra ℤ L) (T' : Subalgebra ↥T L) :
    Spec.map (CommRingCat.ofHom T'.val.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥T ↥T')) =
      Spec.map (CommRingCat.ofHom T.val.toRingHom) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem specMap_val_comp_inclusion (L : Type) [CommRing L] (R T : Subalgebra ℤ L) (h : R ≤ T) :
    Spec.map (CommRingCat.ofHom T.val.toRingHom) ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom) =
      Spec.map (CommRingCat.ofHom R.val.toRingHom) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem fg_restrictScalars' (L : Type) [CommRing L] (T : Subalgebra ℤ L) (T' : Subalgebra ↥T L) (hT : T.FG) (hT' : T'.FG) :
    (T'.restrictScalars ℤ).FG := by
  have i1 : Algebra.FiniteType ℤ ↥T := (Subalgebra.fg_iff_finiteType _).1 hT
  have i2 : Algebra.FiniteType ↥T ↥T' := (Subalgebra.fg_iff_finiteType _).1 hT'
  have i3 : Algebra.FiniteType ℤ ↥T' := Algebra.FiniteType.trans i1 i2
  exact (Subalgebra.fg_iff_finiteType (T'.restrictScalars ℤ)).2 i3

theorem isClosedImmersion_toProj_of_forall {T T' : Type} [CommRing T] [CommRing T'] [Algebra T T']
    {A : Scheme.{0}} {fT : A ⟶ Spec (CommRingCat.of T)} {N : ℕ}
    (toProj : A ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) T)) (htoProj : toProj ≫ ProjSpace.π T N = fT)
    (H : ∀ mT : pullback (toProj ≫ ProjSpace.π T N) (Spec.map (CommRingCat.ofHom (algebraMap T T'))) ⟶
        pullback (ProjSpace.π T N) (Spec.map (CommRingCat.ofHom (algebraMap T T'))),
      mT ≫ pullback.fst _ _ = pullback.fst _ _ ≫ toProj → mT ≫ pullback.snd _ _ = pullback.snd _ _ → IsClosedImmersion mT)
    (toProj' : pullback fT (Spec.map (CommRingCat.ofHom (algebraMap T T'))) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) T'))
    (h1 : toProj' ≫ ProjSpace.map T T' N = pullback.fst _ _ ≫ toProj)
    (h2 : toProj' ≫ ProjSpace.π T' N = pullback.snd _ _) :
    IsClosedImmersion toProj' := by
  subst htoProj
  let eP := (ProjSpace.isPullback_map T T' N).isoPullback
  have hc : IsClosedImmersion (toProj' ≫ eP.hom) := by
    apply H
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, h1]
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, h2]
  have e : toProj' = (toProj' ≫ eP.hom) ≫ eP.inv := by simp
  rw [e]
  infer_instance

end SpreadTop20
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso.SpreadingOutBaseChange"

open FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_pullback_iso (SpreadTop20.quasiCompact_quasiSeparated_finiteType_of_comp_eq)
theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso
    {g d n : ℕ} {k : Type} [Field k] (u : PolarisedAbelianScheme g d n k)
    (σ : SchemeHomOver u.f u.f) (hσiso : IsIso σ.1)
    (hσ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t u.f),
      NeronModelInfra.schemeHomOverComp (u.L.mul t x y) σ =
        u.L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (polarization_condition : ∀ s : ↥(Spec (CommRingCat.of k)), ∃ U : (Spec (CommRingCat.of k)).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback σ.1).obj u.pol) ≅
        (Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj u.pol)) :
    ∃ (R : Subalgebra ℤ k) (_ : R.FG)
      (A₀ : Scheme.{0}) (f₀ : A₀ ⟶ Spec (CommRingCat.of ↥R)) (L₀ : RelativeGroupLaw ↥R f₀)
      (_ : AbelianSchemePropertyBundle ↥R f₀)
      (M₀ : A₀.Modules) (_ : Scheme.Modules.IsInvertible M₀) (_ : Scheme.Modules.ClosedImmersionBySections M₀ f₀)
      (σ₀ : SchemeHomOver f₀ f₀) (_ : IsIso σ₀.1)
      (_ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of ↥R)) (x y : SchemeHomOver t f₀),
        NeronModelInfra.schemeHomOverComp (L₀.mul t x y) σ₀ =
          L₀.mul t (NeronModelInfra.schemeHomOverComp x σ₀) (NeronModelInfra.schemeHomOverComp y σ₀))
      (_ : ∀ s : ↥(Spec (CommRingCat.of ↥R)), ∃ U : (Spec (CommRingCat.of ↥R)).Opens, s ∈ U ∧
        Nonempty ((Scheme.Modules.pullback (f₀ ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback σ₀.1).obj M₀) ≅
          (Scheme.Modules.pullback (f₀ ⁻¹ᵁ U).ι).obj M₀))
      (gA : u.A ⟶ A₀) (hg : CategoryTheory.IsPullback gA u.f f₀ (Spec.map (CommRingCat.ofHom R.val.toRingHom))),
      (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t u.f),
        (u.L.mul t x y).1 ≫ gA =
          (L₀.mul (t ≫ Spec.map (CommRingCat.ofHom R.val.toRingHom))
            ⟨x.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, x.2]⟩
            ⟨y.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, y.2]⟩).1) ∧
      Nonempty ((Scheme.Modules.pullback gA).obj M₀ ≅ u.pol) ∧
      σ.1 ≫ gA = gA ≫ σ₀.1 := by
  classical
  obtain ⟨R, hR, A₀, f₀, L₀, hb, hgc, M₀, hM, σ₀, hσiso, hσ, hpol₀, gA, hg, hmulc, hpoliso, hσc, T, hRT, hT, N, 𝔓, hA⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso
      u σ hσiso hσ polarization_condition
  have := hgc
  have := hb.proper

  have hjT : Spec.map (CommRingCat.ofHom T.val.toRingHom) ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom) = Spec.map (CommRingCat.ofHom R.val.toRingHom) :=
    SpreadTop20.specMap_val_comp_inclusion k R T hRT
  obtain ⟨hbT, hgcT, hMT, hσisoT, hσT, hpolT, hgT, hmulcT, hpolisoT, hσcT⟩ :=
    SpreadingOutBaseChange.abelianSchemeData_of_isPullback (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom)) _ _ hjT L₀ u.L σ u.pol hb hgc M₀ hM σ₀ hσiso hσ hpol₀ gA hg hmulc hpoliso hσc
  have := hgcT
  have := hbT.proper

  obtain ⟨hqc, hqs, hloft⟩ := SpreadTop20.quasiCompact_quasiSeparated_finiteType_of_comp_eq 𝔓.toProj (ProjSpace.π ↥T N) _ 𝔓.toProj_π
  have := hqc
  have := hqs
  have := hloft

  obtain ⟨T', hT', -, H'⟩ :=
    AlgebraicGeometry.IsClosedImmersion.exists_fg_subalgebra_of_isClosedImmersion_pullback_map_of_quasiCompact
      (A₀ := ↥T) (A := k) 𝔓.toProj (ProjSpace.π ↥T N) hA ∅

  have hjT' : Spec.map (CommRingCat.ofHom T'.val.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥T ↥T')) = Spec.map (CommRingCat.ofHom T.val.toRingHom) :=
    SpreadTop20.specMap_val_comp' k T T'
  obtain ⟨hb', hgc', hM', hσiso', hσ', hpol', hg', hmulc', hpoliso', hσc'⟩ :=
    SpreadingOutBaseChange.abelianSchemeData_of_isPullback (Spec.map (CommRingCat.ofHom (algebraMap ↥T ↥T'))) _ _ hjT' (L₀.baseChange (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom))) u.L σ u.pol hbT hgcT _ hMT _ hσisoT hσT hpolT
      _ hgT hmulcT hpolisoT hσcT

  obtain ⟨𝔓', -, hcomm', -⟩ :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback (R := ↥T) (A := ↥T')
      (IsPullback.of_hasPullback (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom))) (Spec.map (CommRingCat.ofHom (algebraMap ↥T ↥T')))) 𝔓
  have hci : IsClosedImmersion 𝔓'.toProj :=
    SpreadTop20.isClosedImmersion_toProj_of_forall 𝔓.toProj 𝔓.toProj_π H' 𝔓'.toProj hcomm' 𝔓'.toProj_π
  refine ⟨T'.restrictScalars ℤ, SpreadTop20.fg_restrictScalars' k T T' hT hT',
    pullback (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom))) (Spec.map (CommRingCat.ofHom (algebraMap ↥T ↥T'))), pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap ↥T ↥T'))),
    (L₀.baseChange (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom))).baseChange (Spec.map (CommRingCat.ofHom (algebraMap ↥T ↥T'))), hb', _, hM', ⟨N, 𝔓', hci⟩, _, hσiso', hσ', hpol', _, hg',
    hmulc', hpoliso', hσc'⟩
end
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso
end FermatProofs
end
