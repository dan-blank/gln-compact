import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.SpreadingOutPolarisedAutomorphism
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafSections.DirectLimit
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.MorphismFromSections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.BaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.TransportIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.DeterminedBySections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.FrameOffSupport
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.IdealPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.PrincipalIdealOnFrame
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.UnitIsoLocalSection
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleTensor.ZeroSchemeIdealIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianDescentToFinitelyGeneratedSubalgebra
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.BaseChangeHom
section
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup
attribute [-instance] CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj
attribute [-simp] AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

noncomputable section

universe u

section FiniteStageCover

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.AlgebraicGeometry NeronModelInfra GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw CerednikDrinfeld.QM AlgebraicGeometry.PolarisedAbelianScheme"

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.hom_ext Spec.map_comp Scheme.Modules.Hom.app_smul Scheme.IdealSheafData.support_comap Scheme.Modules.pullback Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom IsFinite QuasiCompact Spec Spec.map Scheme Scheme.Modules.Hom.id_app Scheme.Modules.Hom.app Proj Flat IsClosedImmersion Scheme.mem_zeroLocus_iff Scheme.Modules.pullbackCongr Scheme.Modules.pullbackPushforwardAdjunction Scheme.Modules.pullbackId Proj.basicOpen Scheme.Modules QuasiSeparated Scheme.Hom.preimage_iSup GeometricallyConnected LocallyOfFinitePresentation Scheme.basicOpen_one Proj.iSup_basicOpen_eq_top Scheme.Hom.comp_preimage Scheme.Modules.conjugateEquiv_pullbackComp_inv Scheme.IdealSheafData.mem_support_iff_of_mem geometrically Scheme.IdealSheafData Scheme.Modules.pullbackComp PolarisedAbelianScheme Scheme.Modules.IsInvertible Scheme.Modules.pullbackUnitIso Scheme.Modules.ProjPresentation ProjSpace.π ProjSpace.irrelevant_le_span_X ProjSpace.map Scheme.Modules.pullbackLocalSection Scheme.Modules.pullbackLocalSection_app Scheme.Modules.IsFrameOn Scheme.Modules.toUnitSection Scheme.Modules.ofUnitSection Scheme.Modules.ofUnitSection_toUnitSection Scheme.Modules.ofUnitSection_injective Scheme.Modules.ofUnitSection_map Scheme.Modules.ofUnitSection_smul Scheme.Modules.zeroSchemeIdeal Scheme.Modules.pullbackSection Scheme.Modules.pullbackSection_def PolarisedAbelianScheme.exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso_of_pullback_pol_iso Scheme.Modules.IsInvertible.exists_forall_app_unit_eq_of_isDirectLimit Scheme.exists_iSup_preimage_eq_top_of_isDirectLimit Scheme.Modules.exists_projPresentation_of_iSup_eq_top Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback Scheme.Modules.ProjPresentation.exists_of_iso Scheme.Modules.ProjPresentation.toProj_eq_of_forall_sections_eq ProjSpace.isPullback_map Scheme.Modules.IsInvertible.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal Scheme.Modules.IsInvertible.comap_zeroSchemeIdeal Scheme.Modules.IsInvertible.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul Scheme.Modules.pullbackUnitIso_hom_app_pullbackLocalSection_toUnitSection Scheme.Modules.zeroSchemeIdeal_comp_eq_of_isIso"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.hom_ext Modules.Hom.app_smul IdealSheafData.support_comap ringCatSheaf Modules.pullback Hom.id_app Hom Γ Modules.Hom.comp_app Hom.app Modules.Hom Modules.Hom.id_app Modules.Hom.app mem_zeroLocus_iff Hom.comp_app basicOpen Modules.pullbackCongr Modules.pullbackPushforwardAdjunction Modules.pullbackId isBasis_affineOpens Modules Hom.preimage_iSup Opens basicOpen_one Hom.comp_preimage Modules.conjugateEquiv_pullbackComp_inv IdealSheafData.mem_support_iff_of_mem PresheafOfModules IdealSheafData Modules.pullbackComp Modules.IsInvertible Modules.pullbackUnitIso Modules.ProjPresentation Modules.pullbackLocalSection Modules.pullbackLocalSection_app Modules.IsFrameOn Modules.toUnitSection Modules.ofUnitSection Modules.ofUnitSection_toUnitSection Modules.ofUnitSection_injective Modules.ofUnitSection_map Modules.ofUnitSection_smul Modules.zeroSchemeIdeal Modules.pullbackSection Modules.pullbackSection_def Modules.IsInvertible.exists_forall_app_unit_eq_of_isDirectLimit exists_iSup_preimage_eq_top_of_isDirectLimit Modules.exists_projPresentation_of_iSup_eq_top Modules.ProjPresentation.exists_baseChange_of_isPullback Modules.ProjPresentation.exists_of_iso Modules.ProjPresentation.toProj_eq_of_forall_sections_eq Modules.IsInvertible.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal Modules.IsInvertible.comap_zeroSchemeIdeal Modules.IsInvertible.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul Modules.pullbackUnitIso_hom_app_pullbackLocalSection_toUnitSection Modules.zeroSchemeIdeal_comp_eq_of_isIso"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext Hom.app_smul pushforwardComp pullback presheaf Hom.comp_app Hom pushforward_map_app Hom.id_app Hom.app pullbackCongr pullbackPushforwardAdjunction pullbackId conjugateEquiv_pullbackComp_inv pullbackComp IsInvertible pullbackUnitIso ProjPresentation pullbackLocalSection pullbackLocalSection_app IsFrameOn toUnitSection ofUnitSection ofUnitSection_toUnitSection ofUnitSection_injective ofUnitSection_map ofUnitSection_smul zeroSchemeIdeal pullbackSection pullbackSection_def IsInvertible.exists_forall_app_unit_eq_of_isDirectLimit exists_projPresentation_of_iSup_eq_top ProjPresentation.exists_baseChange_of_isPullback ProjPresentation.exists_of_iso ProjPresentation.toProj_eq_of_forall_sections_eq IsInvertible.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal IsInvertible.comap_zeroSchemeIdeal IsInvertible.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul pullbackUnitIso_hom_app_pullbackLocalSection_toUnitSection zeroSchemeIdeal_comp_eq_of_isIso"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

end AlgebraicGeometry.Scheme.Modules

namespace NoetherianApproxBaseChange

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R']
variable (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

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

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.FinitelyGeneratedStages (g φ)
theorem isDirectLimit (hB : B.FG) : IsDirectLimit (fun i j h => ⇑(φ B i j h)) (fun i => ⇑(g B i)) where
  surj m := by
    refine ⟨⟨B ⊔ Algebra.adjoin A₀ {m}, hB.sup ⟨{m}, by rw [Finset.coe_singleton]⟩, le_sup_left⟩, ⟨m, ?_⟩, rfl⟩
    exact Algebra.mem_sup_right (Algebra.self_mem_adjoin_singleton A₀ m)
  inj i j mi mj h := ⟨sup B i j, (le_sup_left : i.1 ≤ i.1 ⊔ j.1), (le_sup_right : j.1 ≤ i.1 ⊔ j.1), Subtype.ext h⟩
  compatibility _ _ _ _ := rfl

end FinitelyGeneratedStages
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.FinitelyGeneratedStages"

namespace SpreadingOutBaseChange

open NoetherianApproxBaseChange

p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.FinitelyGeneratedStages"

theorem nonempty_pullback_iso {X P P' : Scheme.{u}} (e : X ≅ P) (cX : P ⟶ P') (gA : X ⟶ P')
    (hgA : gA = e.hom ≫ cX) (M' : P'.Modules) (N : X.Modules)
    (h : Nonempty ((Scheme.Modules.pullback cX).obj M' ≅ (Scheme.Modules.pullback e.inv).obj N)) :
    Nonempty ((Scheme.Modules.pullback gA).obj M' ≅ N) := by
  obtain ⟨e₁⟩ := h
  exact ⟨(Scheme.Modules.pullbackCongr hgA).app M' ≪≫ ((Scheme.Modules.pullbackComp e.hom cX).app M').symm ≪≫
    (Scheme.Modules.pullback e.hom).mapIso e₁ ≪≫ (Scheme.Modules.pullbackComp e.hom e.inv).app N ≪≫
    (Scheme.Modules.pullbackCongr e.hom_inv_id).app N ≪≫ (Scheme.Modules.pullbackId X).app N⟩

end SpreadingOutBaseChange
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.SpreadingOutBaseChange"

namespace AbelianSchemeSpreadingOut

p2m_open "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.NoetherianApproxBaseChange FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.SpreadingOutBaseChange AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.AlgebraicGeometry.Scheme.Modules"

section

variable {k : Type} [Field k] (R : Subalgebra ℤ k) (hR : R.FG)
variable {A₀ : Scheme.{0}} (f₀ : A₀ ⟶ Spec (CommRingCat.of ↥R)) (M₀ : A₀.Modules)
variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) (gA : X ⟶ A₀)
variable (hg : IsPullback gA p f₀ (Spec.map (CommRingCat.ofHom R.val.toRingHom)))

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso (FinitelyGeneratedStages.Idx)
abbrev i₀ : FinitelyGeneratedStages.Idx R := ⟨R, hR, le_rfl⟩

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso (FinitelyGeneratedStages.φ)
abbrev ιst (j : FinitelyGeneratedStages.Idx R) (hij : i₀ R hR ≤ j) : Spec (CommRingCat.of ↥j.1) ⟶ Spec (CommRingCat.of ↥R) :=
  Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R (i₀ R hR) j hij))

theorem specLeg_ιst (j : FinitelyGeneratedStages.Idx R) (hij : i₀ R hR ≤ j) :
    Spec.map (CommRingCat.ofHom (j.1).val.toRingHom) ≫ ιst R hR j hij = Spec.map (CommRingCat.ofHom R.val.toRingHom) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

theorem specTrans_ιst (j j' : FinitelyGeneratedStages.Idx R) (hij : i₀ R hR ≤ j) (hjj' : j ≤ j') :
    Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R j j' hjj')) ≫ ιst R hR j hij = ιst R hR j' (hij.trans hjj') := by
  rw [ιst, ιst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

theorem specLeg_specTrans (j j' : FinitelyGeneratedStages.Idx R) (hjj' : j ≤ j') :
    Spec.map (CommRingCat.ofHom (j'.1).val.toRingHom) ≫ Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R j j' hjj')) =
      Spec.map (CommRingCat.ofHom (j.1).val.toRingHom) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

open FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_pullback_iso.NoetherianApproxBaseChange (baseChangeComparison)
abbrev cst (j : FinitelyGeneratedStages.Idx R) (hij : i₀ R hR ≤ j) : X ⟶ pullback f₀ (ιst R hR j hij) :=
  baseChangeComparison (ιst R hR j hij) p _ _ (specLeg_ιst R hR j hij) gA hg

private def _root_.AbelianSchemeSpreadingOut.trans (j j' : FinitelyGeneratedStages.Idx R) (hij : i₀ R hR ≤ j) (hjj' : j ≤ j') :
    pullback f₀ (ιst R hR j' (hij.trans hjj')) ⟶ pullback f₀ (ιst R hR j hij) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R j j' hjj')))
    (by rw [Category.assoc, specTrans_ιst]; exact pullback.condition)

p2m_export "AbelianSchemeSpreadingOut" "trans"
@[reassoc (attr := simp)]
theorem trans_fst (j j' : FinitelyGeneratedStages.Idx R) (hij : i₀ R hR ≤ j) (hjj' : j ≤ j') :
    trans R hR f₀ j j' hij hjj' ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem trans_snd (j j' : FinitelyGeneratedStages.Idx R) (hij : i₀ R hR ≤ j) (hjj' : j ≤ j') :
    trans R hR f₀ j j' hij hjj' ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R j j' hjj')) := pullback.lift_snd _ _ _

theorem cst_trans (j j' : FinitelyGeneratedStages.Idx R) (hij : i₀ R hR ≤ j) (hjj' : j ≤ j') :
    cst R hR f₀ p gA hg j' (hij.trans hjj') ≫ trans R hR f₀ j j' hij hjj' = cst R hR f₀ p gA hg j hij := by
  apply pullback.hom_ext
  · rw [Category.assoc, trans_fst, baseChangeComparison_fst, baseChangeComparison_fst]
  · rw [Category.assoc, trans_snd, ← Category.assoc, baseChangeComparison_snd, baseChangeComparison_snd, Category.assoc,
      specLeg_specTrans]

attribute [local instance] FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.FinitelyGeneratedStages.instDirectedSystemIdxGCoeRingHomφ
open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso (FinitelyGeneratedStages.g FinitelyGeneratedStages.nonempty)
open FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_pullback_iso.AbelianSchemeSpreadingOut (iSup_preimage_comp_eq_top)
open FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_pullback_iso.NoetherianApproxBaseChange (isPullback_baseChangeComparison)
theorem exists_stage_cover [QuasiCompact f₀] [QuasiSeparated f₀]
    (j : FinitelyGeneratedStages.Idx R) (hij : i₀ R hR ≤ j) {κ : Type} (U : κ → (pullback f₀ (ιst R hR j hij)).Opens)
    (hcov : (⨆ l, (cst R hR f₀ p gA hg j hij) ⁻¹ᵁ U l) = ⊤) :
    ∃ (j' : FinitelyGeneratedStages.Idx R) (hjj' : j ≤ j'), (⨆ l, (trans R hR f₀ j j' hij hjj') ⁻¹ᵁ U l) = ⊤ := by
  have : Nonempty (FinitelyGeneratedStages.Idx R) := FinitelyGeneratedStages.nonempty R hR
  have hc := isPullback_baseChangeComparison (ιst R hR j hij) p _ _ (specLeg_ιst R hR j hij) gA hg
  have hcovZ := iSup_preimage_comp_eq_top hc.isoPullback.inv _ U hcov
  rw [hc.isoPullback_inv_fst] at hcovZ
  obtain ⟨j', hjj', hcov'⟩ :=
    AlgebraicGeometry.Scheme.exists_iSup_preimage_eq_top_of_isDirectLimit (FinitelyGeneratedStages.φ R) (FinitelyGeneratedStages.g R)
      (FinitelyGeneratedStages.isDirectLimit R hR) j (pullback.snd f₀ (ιst R hR j hij)) U hcovZ
  refine ⟨j', hjj', ?_⟩
  let m : pullback f₀ (ιst R hR j' (hij.trans hjj')) ⟶
      pullback (pullback.snd f₀ (ιst R hR j hij)) (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R j j' hjj'))) :=
    pullback.lift (trans R hR f₀ j j' hij hjj') (pullback.snd _ _) (trans_snd R hR f₀ j j' hij hjj')
  have hm : m ≫ pullback.fst _ _ = trans R hR f₀ j j' hij hjj' := pullback.lift_fst _ _ _
  rw [← hm]
  exact iSup_preimage_comp_eq_top _ _ U hcov'

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.SpreadingOutBaseChange"

end AbelianSchemeSpreadingOut
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.SpreadingOutBaseChange"

end FiniteStageCover
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.SpreadingOutBaseChange"

section GlobalSectionPullback

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.AlgebraicGeometry Opposite"

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GlobalSectionHoms

variable {X : Scheme.{u}} {M : X.Modules}

variable {X' : Scheme.{u}}

theorem isClosedImmersion_of_comm_of_isPullback_toProj
    {T : Type} [CommRing T] {k : Type} [CommRing k] [Algebra T k] {N : ℕ}
    {Y : Scheme.{0}} (w : Y ⟶ Spec (CommRingCat.of T))
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) (c : X ⟶ Y)
    (hc : IsPullback c p w (Spec.map (CommRingCat.ofHom (algebraMap T k))))
    (φT : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) T)) (hφT : φT ≫ ProjSpace.π T N = w)
    (φk : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)) [IsClosedImmersion φk]
    (hφk : φk ≫ ProjSpace.π k N = p)
    (hcomm : φk ≫ ProjSpace.map T k N = c ≫ φT) :
    ∀ mA : pullback (φT ≫ ProjSpace.π T N) (Spec.map (CommRingCat.ofHom (algebraMap T k))) ⟶
        pullback (ProjSpace.π T N) (Spec.map (CommRingCat.ofHom (algebraMap T k))),
      mA ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φT → mA ≫ pullback.snd _ _ = pullback.snd _ _ →
      IsClosedImmersion mA := by
  intro mA h1 h2
  have hc' : IsPullback c p (φT ≫ ProjSpace.π T N) (Spec.map (CommRingCat.ofHom (algebraMap T k))) := by
    rw [hφT]; exact hc
  have hV := ProjSpace.isPullback_map T k N
  have e : hc'.isoPullback.hom ≫ mA = φk ≫ hV.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, h1, ← Category.assoc, hc'.isoPullback_hom_fst, ← hcomm, Category.assoc,
        hV.isoPullback_hom_fst]
    · rw [Category.assoc, h2, hc'.isoPullback_hom_snd, Category.assoc, hV.isoPullback_hom_snd, hφk]
  have e' : mA = hc'.isoPullback.inv ≫ φk ≫ hV.isoPullback.hom := by
    rw [← e, Iso.inv_hom_id_assoc]
  rw [e']
  infer_instance

end GlobalSectionHoms
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.SpreadingOutBaseChange"

namespace GlobalSectionHoms

p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.AlgebraicGeometry.Scheme.Modules"

variable {X Y Z : Scheme.{0}}

open FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_pullback_iso.GlobalSectionHoms (pullbackGlobalSection₂)
theorem pullbackComp_inv_app_app_pullbackGlobalSection (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) (m : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app ⊤ (pullbackGlobalSection₂ (f ≫ g) m) = pullbackGlobalSection₂ f (pullbackGlobalSection₂ g m) := by
  have h1 := CategoryTheory.unit_conjugateEquiv
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pullbackPushforwardAdjunction (f ≫ g)) (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h1
  have h2 := congrArg (fun k => Scheme.Modules.Hom.app k ⊤ m) h1
  dsimp only at h2
  erw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app] at h2
  erw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h2
  exact h2.symm

theorem pullbackComp_hom_app_app_pullbackGlobalSection (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) (m : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackComp f g).hom.app M).app ⊤ (pullbackGlobalSection₂ f (pullbackGlobalSection₂ g m)) = pullbackGlobalSection₂ (f ≫ g) m := by
  rw [← pullbackComp_inv_app_app_pullbackGlobalSection]
  change (((Scheme.Modules.pullbackComp f g).inv.app M) ≫ ((Scheme.Modules.pullbackComp f g).hom.app M)).app ⊤
    (pullbackGlobalSection₂ (f ≫ g) m) = _
  rw [Iso.inv_hom_id_app, Scheme.Modules.Hom.id_app]
  rfl

theorem pullbackGlobalSection_app (f : X ⟶ Y) {N N' : Y.Modules} (φ : N ⟶ N') (y : Γ(N, ⊤)) :
    pullbackGlobalSection₂ f (φ.app ⊤ y) = ((Scheme.Modules.pullback f).map φ).app ⊤ (pullbackGlobalSection₂ f y) :=
  Scheme.Modules.pullbackLocalSection_app f φ y

def compIso (c : X ⟶ Y) (r : Y ⟶ Z) {N : Z.Modules} {N' : Y.Modules} (θ : (Scheme.Modules.pullback r).obj N ≅ N')
    {M' : X.Modules} (e₁ : (Scheme.Modules.pullback (c ≫ r)).obj N ≅ M') :
    (Scheme.Modules.pullback c).obj N' ≅ M' :=
  (Scheme.Modules.pullback c).mapIso θ.symm ≪≫ (Scheme.Modules.pullbackComp c r).app N ≪≫ e₁

open FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_exists_monoidHom_pt_comp_eq_act_eq_of_isPullback.AlgebraicGeometry.Scheme.Modules.Iso (inv_app_hom_app_apply)
theorem compIso_hom_app_pullbackGlobalSection (c : X ⟶ Y) (r : Y ⟶ Z) {N : Z.Modules} {N' : Y.Modules}
    (θ : (Scheme.Modules.pullback r).obj N ≅ N') {M' : X.Modules} (e₁ : (Scheme.Modules.pullback (c ≫ r)).obj N ≅ M')
    (y : Γ(N, ⊤)) :
    (compIso c r θ e₁).hom.app ⊤ (pullbackGlobalSection₂ c (θ.hom.app ⊤ (pullbackGlobalSection₂ r y))) = e₁.hom.app ⊤ (pullbackGlobalSection₂ (c ≫ r) y) := by
  change e₁.hom.app ⊤ (((Scheme.Modules.pullbackComp c r).hom.app N).app ⊤
    (((Scheme.Modules.pullback c).map θ.inv).app ⊤ (pullbackGlobalSection₂ c (θ.hom.app ⊤ (pullbackGlobalSection₂ r y))))) = _
  rw [← pullbackGlobalSection_app, inv_app_hom_app_apply, pullbackComp_hom_app_app_pullbackGlobalSection]

end GlobalSectionHoms
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.SpreadingOutBaseChange"

namespace StageProjPresentation

p2m_open "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.NoetherianApproxBaseChange FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.AbelianSchemeSpreadingOut FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.GlobalSectionHoms AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.AlgebraicGeometry.Scheme.Modules"

section

variable {k : Type} [Field k] (R : Subalgebra ℤ k) (hR : R.FG)
variable {A₀ : Scheme.{0}} (f₀ : A₀ ⟶ Spec (CommRingCat.of ↥R)) (M₀ : A₀.Modules)

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso (FinitelyGeneratedStages.Idx)
def θst (j j' : FinitelyGeneratedStages.Idx R) (hij : i₀ R hR ≤ j) (hjj' : j ≤ j') :
    (Scheme.Modules.pullback (trans R hR f₀ j j' hij hjj')).obj
        ((Scheme.Modules.pullback (pullback.fst f₀ (ιst R hR j hij))).obj M₀) ≅
      (Scheme.Modules.pullback (pullback.fst f₀ (ιst R hR j' (hij.trans hjj')))).obj M₀ :=
  (Scheme.Modules.pullbackComp (trans R hR f₀ j j' hij hjj') (pullback.fst f₀ (ιst R hR j hij))).app M₀ ≪≫
    (Scheme.Modules.pullbackCongr (trans_fst R hR f₀ j j' hij hjj')).app M₀

variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) (gA : X ⟶ A₀)

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso (FinitelyGeneratedStages.g FinitelyGeneratedStages.nonempty)
open FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_pullback_iso.GlobalSectionHoms (exists_projPresentation_of_iSup_nonvanishingLocus_eq_top iSup_nonvanishingLocus_app_pullbackGlobalSection_eq_top iSup_preimage_nonvanishingLocus_eq_top_of_unit nv pullbackGlobalSection₂)
open FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_pullback_iso.NoetherianApproxBaseChange (isPullback_baseChangeComparison)
theorem stage_tail (hg : IsPullback gA p f₀ (Spec.map (CommRingCat.ofHom R.val.toRingHom)))
    [QuasiCompact f₀] [QuasiSeparated f₀] (hM : Scheme.Modules.IsInvertible M₀)
    (j : FinitelyGeneratedStages.Idx R) (hij : i₀ R hR ≤ j) {N : ℕ}
    (t : Fin (N + 1) → Γ((Scheme.Modules.pullback
      (pullback.fst f₀ (ιst R hR j hij))).obj M₀, ⊤))
    (𝔓' : Scheme.Modules.ProjPresentation ((Scheme.Modules.pullback gA).obj M₀) p N) [IsClosedImmersion 𝔓'.toProj]
    (hsec : ∀ (c : X ⟶ Limits.pullback f₀ (ιst R hR j hij)),
        c ≫ Limits.pullback.fst f₀ (ιst R hR j hij) = gA →
        c ≫ Limits.pullback.snd f₀ (ιst R hR j hij) =
          p ≫ Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.g R j)) →
        ∃ e : (Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback
              (Limits.pullback.fst f₀ (ιst R hR j hij))).obj M₀) ≅
            (Scheme.Modules.pullback gA).obj M₀,
          ∀ l, e.hom.app ⊤ (pullbackGlobalSection₂ c (t l)) = 𝔓'.σ l) :
    ∃ (T : Subalgebra ℤ k) (hRT : R ≤ T) (_ : T.FG) (N' : ℕ)
      (𝔓 : Scheme.Modules.ProjPresentation
        ((Scheme.Modules.pullback
          (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom)))).obj M₀)
        (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom))) N'),
      ∀ mA : pullback (𝔓.toProj ≫ ProjSpace.π ↥T N') (Spec.map (CommRingCat.ofHom (algebraMap ↥T k))) ⟶
          pullback (ProjSpace.π ↥T N') (Spec.map (CommRingCat.ofHom (algebraMap ↥T k))),
        mA ≫ pullback.fst _ _ = pullback.fst _ _ ≫ 𝔓.toProj → mA ≫ pullback.snd _ _ = pullback.snd _ _ →
        IsClosedImmersion mA := by
  have : Nonempty (FinitelyGeneratedStages.Idx R) := FinitelyGeneratedStages.nonempty R hR

  obtain ⟨e, he⟩ := hsec (cst R hR f₀ p gA hg j hij)
    (baseChangeComparison_fst (ιst R hR j hij) p _ _ (specLeg_ιst R hR j hij) gA hg)
    (baseChangeComparison_snd (ιst R hR j hij) p _ _ (specLeg_ιst R hR j hij) gA hg)
  have hMj : Scheme.Modules.IsInvertible
      ((Scheme.Modules.pullback (pullback.fst f₀ (ιst R hR j hij))).obj M₀) := hM.pullback _
  have hcov : (⨆ l, (cst R hR f₀ p gA hg j hij) ⁻¹ᵁ nv (t l)) = ⊤ :=
    iSup_preimage_nonvanishingLocus_eq_top_of_unit hMj 𝔓' (cst R hR f₀ p gA hg j hij) t e he

  obtain ⟨j', hjj', hcov'⟩ := exists_stage_cover R hR f₀ p gA hg j hij (fun l => nv (t l)) hcov

  have hMj' : Scheme.Modules.IsInvertible
      ((Scheme.Modules.pullback (pullback.fst f₀ (ιst R hR j' (hij.trans hjj')))).obj M₀) := hM.pullback _
  have hU' : (⨆ l, nv ((θst R hR f₀ M₀ j j' hij hjj').hom.app ⊤ (pullbackGlobalSection₂ (trans R hR f₀ j j' hij hjj') (t l)))) = ⊤ :=
    iSup_nonvanishingLocus_app_pullbackGlobalSection_eq_top hMj (trans R hR f₀ j j' hij hjj') (θst R hR f₀ M₀ j j' hij hjj') t hcov'
  obtain ⟨𝔓, h𝔓σ, -⟩ := exists_projPresentation_of_iSup_nonvanishingLocus_eq_top (pullback.snd f₀ (ιst R hR j' (hij.trans hjj')))
    hMj' N (fun l => (θst R hR f₀ M₀ j j' hij hjj').hom.app ⊤ (pullbackGlobalSection₂ (trans R hR f₀ j j' hij hjj') (t l))) hU'

  have hc' : IsPullback (cst R hR f₀ p gA hg j' (hij.trans hjj')) p (pullback.snd f₀ (ιst R hR j' (hij.trans hjj')))
      (Spec.map (CommRingCat.ofHom (algebraMap ↥j'.1 k))) :=
    isPullback_baseChangeComparison (ιst R hR j' (hij.trans hjj')) p _ _ (specLeg_ιst R hR j' (hij.trans hjj')) gA hg
  obtain ⟨𝔓k, hσk, hcommk, -⟩ :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback (R := ↥j'.1) (A := k) hc' 𝔓

  obtain ⟨e₁, he₁⟩ := hsec (cst R hR f₀ p gA hg j' (hij.trans hjj') ≫ trans R hR f₀ j j' hij hjj')
    (by rw [cst_trans]; exact baseChangeComparison_fst (ιst R hR j hij) p _ _ (specLeg_ιst R hR j hij) gA hg)
    (by rw [cst_trans]; exact baseChangeComparison_snd (ιst R hR j hij) p _ _ (specLeg_ιst R hR j hij) gA hg)
  obtain ⟨𝔓'', h𝔓''π, h𝔓''σ⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_of_iso 𝔓k
    (compIso (cst R hR f₀ p gA hg j' (hij.trans hjj')) (trans R hR f₀ j j' hij hjj') (θst R hR f₀ M₀ j j' hij hjj') e₁)
  have hσ'' : ∀ i, 𝔓''.σ i = 𝔓'.σ i := fun i => by
    rw [h𝔓''σ, hσk, ← he₁ i, h𝔓σ]
    exact compIso_hom_app_pullbackGlobalSection _ _ _ e₁ (t i)
  have heq : 𝔓''.toProj = 𝔓'.toProj :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.toProj_eq_of_forall_sections_eq 𝔓'' 𝔓' hσ''
  have : IsClosedImmersion 𝔓k.toProj := by rw [← h𝔓''π, heq]; infer_instance

  exact ⟨j'.1, j'.2.2, j'.2.1, N, 𝔓,
    isClosedImmersion_of_comm_of_isPullback_toProj (pullback.snd f₀ (ιst R hR j' (hij.trans hjj'))) p
      (cst R hR f₀ p gA hg j' (hij.trans hjj')) hc' 𝔓.toProj 𝔓.toProj_π 𝔓k.toProj 𝔓k.toProj_π hcommk⟩

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.SpreadingOutBaseChange"

end StageProjPresentation
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.SpreadingOutBaseChange"

end GlobalSectionPullback
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.SpreadingOutBaseChange"

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.PolarisedAbelianScheme"

attribute [local instance] MvPolynomial.gradedAlgebra

attribute [local instance] FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.FinitelyGeneratedStages.instDirectedSystemIdxGCoeRingHomφ
open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso (FinitelyGeneratedStages.Idx FinitelyGeneratedStages.g FinitelyGeneratedStages.nonempty FinitelyGeneratedStages.φ)
theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso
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
      (_ : GeometricallyConnected f₀)
      (M₀ : A₀.Modules) (_ : Scheme.Modules.IsInvertible M₀)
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
      σ.1 ≫ gA = gA ≫ σ₀.1 ∧
      ∃ (T : Subalgebra ℤ k) (hRT : R ≤ T) (_ : T.FG) (N : ℕ)
        (𝔓 : Scheme.Modules.ProjPresentation
          ((Scheme.Modules.pullback
            (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom)))).obj M₀)
          (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom))) N),
        ∀ mA : pullback (𝔓.toProj ≫ ProjSpace.π ↥T N) (Spec.map (CommRingCat.ofHom (algebraMap ↥T k))) ⟶
            pullback (ProjSpace.π ↥T N) (Spec.map (CommRingCat.ofHom (algebraMap ↥T k))),
          mA ≫ pullback.fst _ _ = pullback.fst _ _ ≫ 𝔓.toProj → mA ≫ pullback.snd _ _ = pullback.snd _ _ →
          IsClosedImmersion mA := by
  obtain ⟨R, hR, A₀, f₀, L₀, hb, hgc, M₀, hM, σ₀, hσiso, hσ₀, hpol₀, gA, hg, hmulc, hmod, hσc⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso_of_pullback_pol_iso
      u σ hσiso hσ polarization_condition
  obtain ⟨epol⟩ := hmod
  have := hb.proper
  have : Nonempty (FinitelyGeneratedStages.Idx R) := FinitelyGeneratedStages.nonempty R hR

  obtain ⟨N, 𝔓k, hci⟩ := u.pol_veryAmple
  obtain ⟨𝔓', h𝔓'π, h𝔓'σ⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_of_iso 𝔓k epol.symm
  have : IsClosedImmersion 𝔓'.toProj := by rw [h𝔓'π]; exact hci

  obtain ⟨j, hij, t, hsec⟩ :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_forall_app_unit_eq_of_isDirectLimit
      (FinitelyGeneratedStages.φ R) (FinitelyGeneratedStages.g R) (FinitelyGeneratedStages.isDirectLimit R hR) (⟨R, hR, le_rfl⟩ : FinitelyGeneratedStages.Idx R)
      f₀ gA u.f hg M₀ hM 𝔓'.σ

  obtain ⟨T, hRT, hT, N', 𝔓, hA⟩ := StageProjPresentation.stage_tail R hR f₀ M₀ u.f gA hg hM j hij t 𝔓' hsec
  exact ⟨R, hR, A₀, f₀, L₀, hb, hgc, M₀, hM, σ₀, hσiso, hσ₀, hpol₀, gA, hg, hmulc, ⟨epol⟩, hσc, T, hRT, hT, N', 𝔓, hA⟩

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso.SpreadingOutBaseChange"
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_projPresentation_pullback_isClosedImmersion_of_pullback_pol_iso
end FermatProofs
end
