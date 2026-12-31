import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.OpenSubgroupType.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.MaximalProPQuotient.FaithfulAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.MaximalProPQuotient.SecondHomologyCondition
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Transport.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.GenusComparison.QuotientComparison
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Assembly.ConverseAndInstances
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Converse.ProPGroupOfCurve
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.SmoothCurveNoNode
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Main

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (largest_proL_quotient_holds place_orbits_holds absoluteGalois_surjection_holds curve_group_quotient_holds larger_normal_subgroup_fixedField_holds openSubgroup_riemannHurwitz_holds towerChainUnion_holds)

theorem openSubgroupIsSurfaceGroup_holds : OpenSubgroupIsSurfaceGroup := OpenSubgroupType.openSubgroupIsSurfaceGroup_of_hasType CurveGroupType.openSubgroupHasType_holds

variable (p : ℕ) [Fact p.Prime]

theorem maximal_proP_quotient_surface_group_holds : Sur_Cut p := MaximalProPQuotient₂.maximalProPQuotient_surfaceGroup_of_open p openSubgroupIsSurfaceGroup_holds largest_proL_quotient_holds
theorem faithfulActionStatement_holds₂ : FaithfulActionStatement p := MaximalProPQuotient₂.faithfulAction_of_openSubgroupIsSurfaceGroup p openSubgroupIsSurfaceGroup_holds largest_proL_quotient_holds
theorem secondHomologyConditionTransfer_holds : SecondHomologyConditionTransfer p := MaximalProPQuotient₂.secondHomologyConditionTransfer_of_surfaceGroup p openSubgroupIsSurfaceGroup_holds largest_proL_quotient_holds
theorem completeCurveProPIsomorphisms_holds : CompleteCurveProPIsomorphisms p := CurveGroupIsomorphisms.isomTheoremCompleteCurves_holds p
theorem quotient_comparison_holds : Cmp_Cut p := GenusComparison.quotient_comparison_of_genus_bound p (faithfulActionStatement_holds₂ p) (maximal_proP_quotient_surface_group_holds p) largest_proL_quotient_holds place_orbits_holds absoluteGalois_surjection_holds ProPCurveIsomorphisms.riemannHurwitzWithPoints_holds
  (DeterminantFactorization.surfaceSubgroupFirstProperty_holds p) (ClosedSurfaceTowers.unramifiedQuotientGenusBound_holds₂ p)
theorem tower_transport_holds : Tr_Cut p := Tr.tower_transport_of_curve_isomorphisms p curve_group_quotient_holds (CurveSurfaceGroup.curveGroupExists_holds p) (CurveSurfaceGroup.w86_Sec p) (CurveSurfaceGroup.w86_Rho p) (ProPCurveIsomorphisms.place_stabilisers_holds p)
  (ClosedSurfaceTowers.unramifiedQuotientGenusBound_holds₂ p) (completeCurveProPIsomorphisms_holds p)
theorem sameGenusQuotientIsWhole_holds : SameGenusQuotientIsWhole p := CompleteCurveGroup.sameGenusQuotientIsWhole_of_typeTheorem p CurveGroupType.curveGroup_typeTheorem_holds (CurveGroupType.arithmeticGroupExists_holds p) (CurveGroupType.curveModels_holds p)
theorem coreStatement_holds₃ : CoreStatement₂ p := ChainOfTowers.coreStatement_of_towerChainUnion p largest_proL_quotient_holds (maximal_proP_quotient_surface_group_holds p) (ProPCurveIsomorphisms.place_stabilisers_holds p) (tower_transport_holds p) (quotient_comparison_holds p)
  (larger_normal_subgroup_fixedField_holds p) openSubgroup_riemannHurwitz_holds (towerChainUnion_holds p) curve_group_quotient_holds (sameGenusQuotientIsWhole_holds p) (by
    obtain ⟨M, _, _, _, _, _, -⟩ := (CurveGroupType.curveModels_holds p).2 0 0
    obtain ⟨_, _, _, _, _, _, _, -, -, -, ε, -, -, h⟩ :=
      CompleteCurveGroup.exists_completeCurve_surfaceGroup_presentation p CurveGroupType.curveGroup_typeTheorem_holds (CurveGroupType.arithmeticGroupExists_holds p) (CurveGroupType.curveModels_holds p) M
    exact ⟨ε, h⟩)
theorem levels_statement_holds : Lvl_Cut p := ChainOfTowers.levels_of_curveGroupExists p largest_proL_quotient_holds (maximal_proP_quotient_surface_group_holds p) (larger_normal_subgroup_fixedField_holds p) openSubgroup_riemannHurwitz_holds curve_group_quotient_holds (PuncturedLineGroup.Cv.curveQuotientField_QA_holds p)
  (CurveSurfaceGroup.curveGroupExists_holds p) (ClosedSurfaceTowers.unramifiedQuotientGenusBound_holds₂ p)
theorem proPLocalConverse_three_conditions : ProPLocalConverse p (cS p) ∧ ProPLocalConverse p (cG p) ∧ ProPLocalConverse p (cW p) :=
  Cv.proPLocalConverse_three_conditions_of_noNode p (ClosedSurfaceTowers.localTheoremConverse_holds p) (NodalSurfaceGroup.smoothCurveGroupNoNode_holds₂ p) (SmoothCurveNoNode.smoothCurve_NS_holds p) (SmoothCurveNoNode.smoothCurve_WE_holds p)
theorem p2_of_top0 (C : ExtensionCondition p) (h : ProPLocalTheorem p C) : P2 p C := ChainOfTowers.profinite_local_theorem_of_proP p largest_proL_quotient_holds (maximal_proP_quotient_surface_group_holds p) (secondHomologyConditionTransfer_holds p) (coreStatement_holds₃ p) C h
theorem converse_of_proPLocalConverse (C : ExtensionCondition p) (h : ProPLocalConverse p C) : Conv p C :=
  ChainOfTowers.profinite_converse_of_proP_converse p largest_proL_quotient_holds (maximal_proP_quotient_surface_group_holds p) (secondHomologyConditionTransfer_holds p) (levels_statement_holds p) CurveGroupType.curveGroup_typeTheorem_holds C h
theorem converse_section_condition : Conv p (cS p) := converse_of_proPLocalConverse p _ (proPLocalConverse_three_conditions p).1
theorem converse_weight_condition : Conv p (cW p) := converse_of_proPLocalConverse p _ (proPLocalConverse_three_conditions p).2.2
theorem instances_section_condition : Inst p (cS p) := ChainOfTowers.instances_of_converse p CurveGroupType.curveGroup_typeTheorem_holds (CurveGroupType.arithmeticGroupExists_holds p) (CurveGroupType.curveModels_holds p) _ (converse_section_condition p)
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem
