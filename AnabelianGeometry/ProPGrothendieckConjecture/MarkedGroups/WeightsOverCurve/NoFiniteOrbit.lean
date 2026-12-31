import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.K
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData totallyDisconnectedSpace_of_exact exists_continuous_conj_action_on_normal)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
theorem weightsOverCurve_WG_holds : K.PuncturedWeightsAtPoint := by
  obtain ⟨-, -, -, -, c5, ld, gd, kf, ni, lf, gv, g0, go, -, zs, iz, i0, i1, iw, ww, -⟩ := onePuncture_OfV1_holds
  have ld := ld unipotent_an_holds unipotent_rp_holds onePuncture_loopLeadingTerm_holds
  have gd := gd unipotent_rp_holds onePunctureFamily_C4 (c5 onePuncture_loopLeadingTerm_holds onePuncture_weightFiltration_holds) ld.1 ld.2
  have i0 := i0 unipotent_an_holds unipotent_op_holds unipotent_ha_holds unipotent_sf_holds
  exact weightLifting_of_CP_WT onePunctureCurves_CP_holds (onePunctureWeights_of_HA_PT_WW unipotent_ha_holds genusZero_PT_holds (ww unipotent_op_holds unipotent_jd_holds (ni unipotent_rp_holds unipotent_op_holds (kf unipotent_an_holds unipotent_rp_holds unipotent_k0_holds unipotent_op_holds unipotent_kb_holds unipotent_kx_holds) gd unipotent_yf_holds unipotent_mi_holds) unipotent_mb_holds
    (go unipotent_rp_holds gd (GK_of_AN_LI_RP_K0_DC unipotent_an_holds unipotent_li_holds unipotent_rp_holds unipotent_k0_holds unipotent_dc_holds) (lf unipotent_rp_holds).1 (gv genusZero_GW_holds) (g0 unipotent_an_holds)) unipotent_uu_holds
    (iw unipotent_an_holds unipotent_op_holds unipotent_ha_holds unipotent_av_holds onePunctureAssembly_CS_holds i0 (i1 unipotent_an_holds unipotent_op_holds unipotent_ha_holds unipotent_sf_holds (lf unipotent_rp_holds).2 (iz unipotent_an_holds unipotent_op_holds unipotent_cm_holds (zs unipotent_an_holds unipotent_li_holds unipotent_dc_holds unipotent_op_holds)) i0)) unipotentFunctionsStatement_holds unipotent_jj_holds))
end ProPGrothendieck.MarkedSurfaceGroups
