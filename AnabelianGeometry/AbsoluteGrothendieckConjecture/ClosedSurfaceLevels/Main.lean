import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.ProPQuotientInvariants.Genus
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.ProPQuotientInvariants.SurvivingEdge
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.ProPQuotientInvariants.ProcyclicSubgroups
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.Existence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GluingAndThickness
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.ProPQuotientInvariants.EdgeGroupExponent
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Projectivity.InfiniteIndexProjective
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.ProPExtension.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.ProPExtension.TorsionFree
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.ProPExtension.Kernel
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Levels.Exactness
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Levels.OneLevel
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Levels.Exponent
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Towers.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Counting.RankBound
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.StabiliserFields.Conclusion
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Dichotomy.VertexInvariants
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Dichotomy.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.NoNode.CompleteCurve
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.NoNode.SurvivingVertex
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.NoNode.StabiliserImage
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Chains.Counting
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Chains.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.GraphContraction.BivalentVertices
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.GraphContraction.TwoFixedVertices
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.GraphContraction.EdgeContraction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.LevelIdentification.Construction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.LevelIdentification.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Unramified.RiemannHurwitz
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Unramified.GoingUp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.TowerComparison.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Comparison

namespace AbsoluteGrothendieck.ClosedGroupLevels
variable (p : ℕ) [Fact p.Prime]

theorem proP_quotient_invariants_holds : QuotientGenusAndHomologyAction p :=
  ProPQuotientInvariants.nu_num p
theorem closedGroupLevels_Rk0 : OpenSubgroupRank p :=
  ProPQuotientInvariants.nu_rk p
theorem infinite_index_projective_holds : Prj_Cut p :=
  LevelProjectivity.projective_of_infinite_index p
theorem level_proP_extension_holds : Quo_Cut p :=
  ProPExtension.level_proP_extension p
theorem normalizerNoPTorsion_holds : NormalizerModResidualNoPTorsion p :=
  ProPExtension.normalizerNoPTorsion_of_invariants p (proP_quotient_invariants_holds p)
theorem levelTrees_holds₂ : LevelTrees p :=
  Lv.levelTrees_of_proP_extension p (level_proP_extension_holds p)
theorem levelNodeIffTree_holds : LevelNodeIffTree p :=
  Lv.levelNodeIffTree_of_proP_extension p (level_proP_extension_holds p)
theorem oneCuspOpenSubgroup_holds₂ : OneCaseStatement p :=
  Lv.oneCuspOpenSubgroup_of_levelTrees₂ p (proP_quotient_invariants_holds p) (levelTrees_holds₂ p)
theorem level_exactness_holds : Exa_Cut p :=
  Lv.level_exactness_of_levelTrees₂ p (levelTrees_holds₂ p)
theorem level_exponent_holds : FirstAuxiliaryStatement p :=
  Lv.level_exponent_of_levelTrees p (proP_quotient_invariants_holds p) (levelTrees_holds₂ p)
theorem cyclotomicCharacterLaws_holds₃ : CyclotomicCharacterLaws p :=
  ProPQuotientInvariants.nu_chi p (level_exponent_holds p)
theorem twistedConjugationAction_holds₃ : TwistedConjugationAction p :=
  Tw.tw_main p (level_proP_extension_holds p) (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p)
theorem levelKernelGroups_holds : LevelKernelGroupsStatement p :=
  ProPExtension.levelKernelGroups_of_normalizerNoPTorsion p (normalizerNoPTorsion_holds p) (oneCuspOpenSubgroup_holds₂ p) (twistedConjugationAction_holds₃ p)
theorem invertedEdgeVanishes_holds₂ : InvertedEdgeVanishes p :=
  LevelCounting.invertedEdgeVanishes_of_hypotheses p (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p) (normalizerNoPTorsion_holds p) (levelNodeIffTree_holds p)
theorem closedSurfaceLevels_aw_holds : CompatibleCharactersExtend p :=
  LevelCounting.aw_of_levelTrees_of_oneCuspOpenSubgroup p (closedGroupLevels_Rk0 p) (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p) (levelKernelGroups_holds p) (level_exactness_holds p)
theorem closedGroupLevels_B : B_Cut p :=
  LevelCounting.rankBound_of_normalizerNoPTorsion p (closedGroupLevels_Rk0 p) (normalizerNoPTorsion_holds p) (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p) (invertedEdgeVanishes_holds₂ p)
theorem closedGroupLevels_B1 : B1_Cut p :=
  LevelCounting.rankBound_variant_of_levelTrees p (closedGroupLevels_Rk0 p) (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p) (invertedEdgeVanishes_holds₂ p)
theorem closedGroupLevels_Fld1 : TowerQuotientByStabiliser p :=
  Fd.fd_one p (oneCuspOpenSubgroup_holds₂ p) (levelKernelGroups_holds p) (twistedConjugationAction_holds₃ p) (invertedEdgeVanishes_holds₂ p) (proP_quotient_invariants_holds p) (infinite_index_projective_holds p) (levelNodeIffTree_holds p)
theorem closedGroupLevels_A : A_Cut p :=
  LevelDichotomy.dichotomy_A (levelTrees_holds₂ p) (levelNodeIffTree_holds p) (oneCuspOpenSubgroup_holds₂ p) (twistedConjugationAction_holds₃ p) (invertedEdgeVanishes_holds₂ p) (closedSurfaceLevels_aw_holds p) (closedGroupLevels_Fld1 p)
theorem vertexStabilizerImageDichotomy_holds : VertexStabilizerImageDichotomy p :=
  LevelDichotomy.vertexStabilizerImageDichotomy_of_invertedEdgeVanishes (closedGroupLevels_Rk0 p) (levelTrees_holds₂ p) (levelNodeIffTree_holds p) (oneCuspOpenSubgroup_holds₂ p) (twistedConjugationAction_holds₃ p) (invertedEdgeVanishes_holds₂ p) (closedGroupLevels_B1 p) (closedGroupLevels_Fld1 p) (closedGroupLevels_A p)
theorem completeCurve_no_node_holds : TowerGroupHasNoNode p :=
  NoNodeCase.completeCurve_tower_no_node p
theorem exists_alive_vertex_holds : Alv_Cut p :=
  NoNodeCase.exists_alive_vertex_of_dichotomy p (proP_quotient_invariants_holds p) (level_proP_extension_holds p) (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p) (twistedConjugationAction_holds₃ p) (closedGroupLevels_Fld1 p) (vertexStabilizerImageDichotomy_holds p) (completeCurve_no_node_holds p)
theorem stabiliser_fields_holds : Fld_Cut p :=
  Fd.fd_top p (closedGroupLevels_Fld1 p) (exists_alive_vertex_holds p)
theorem closedGroupLevels_Eq : Eq_Cut p :=
  Ch.levelEquality_of_hypotheses (levelTrees_holds₂ p) (levelNodeIffTree_holds p) (oneCuspOpenSubgroup_holds₂ p) (twistedConjugationAction_holds₃ p) (invertedEdgeVanishes_holds₂ p) (closedGroupLevels_A p) (closedGroupLevels_B p) (exists_alive_vertex_holds p) (stabiliser_fields_holds p)
theorem compatibleCharacterCountEq_holds : CompatibleCharacterCountEq p :=
  Ch.compatibleCharacterCountEq_of_hypotheses (levelTrees_holds₂ p) (levelNodeIffTree_holds p) (oneCuspOpenSubgroup_holds₂ p) (twistedConjugationAction_holds₃ p) (invertedEdgeVanishes_holds₂ p) (closedGroupLevels_A p) (closedGroupLevels_B p) (exists_alive_vertex_holds p) (stabiliser_fields_holds p)
theorem orbitCountBound_holds₂ : OrbitCountBound p :=
  Ch.orbitCountBound_of_hypotheses (levelTrees_holds₂ p) (levelNodeIffTree_holds p) (oneCuspOpenSubgroup_holds₂ p) (twistedConjugationAction_holds₃ p) (invertedEdgeVanishes_holds₂ p) (closedGroupLevels_A p) (closedGroupLevels_B p) (exists_alive_vertex_holds p) (stabiliser_fields_holds p)
theorem good_graph_holds : Good_Cut p :=
  Gd.good_graph_of_bivalent_contraction p
theorem two_fixed_vertices_holds : Fix_Cut p :=
  Gd.le_edge_group_of_fixes_two_vertices p
theorem level_edge_contraction_holds : FewerEdgesLargerVertexGroups₂ p :=
  Gd.edge_contraction_holds p
theorem vertexImageHasNoNode_holds : VertexImageHasNoNode p :=
  NoNodeCase.vertexImageHasNoNode_of_levelKernelGroups p (level_proP_extension_holds p) (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p) (levelKernelGroups_holds p) (twistedConjugationAction_holds₃ p) (invertedEdgeVanishes_holds₂ p) (stabiliser_fields_holds p) (closedGroupLevels_Eq p)
theorem level_identification_construction_holds : Bld_Cut p :=
  Id.level_identification_construction_of p (proP_quotient_invariants_holds p) (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p) (level_exactness_holds p) (levelKernelGroups_holds p) (twistedConjugationAction_holds₃ p) (invertedEdgeVanishes_holds₂ p) (stabiliser_fields_holds p) (closedGroupLevels_Eq p)
theorem level_identification_holds : Id_Cut p :=
  Id.id_main p (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p) (invertedEdgeVanishes_holds₂ p) (closedGroupLevels_Eq p) (level_identification_construction_holds p) (good_graph_holds p) (two_fixed_vertices_holds p) (level_edge_contraction_holds p) (vertexImageHasNoNode_holds p)
theorem closedGroupLevels_Ch2 : LevelChains p :=
  Ch.levelChains_of_hypotheses (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p) (levelNodeIffTree_holds p) (invertedEdgeVanishes_holds₂ p) (exists_alive_vertex_holds p) (closedGroupLevels_Eq p) (level_identification_holds p)
theorem riemannHurwitzFormula_holds₂ : RiemannHurwitzFormula p :=
  Un.riemannHurwitzFormula_of_levelTrees₂ p (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p) (twistedConjugationAction_holds₃ p) (stabiliser_fields_holds p) (closedGroupLevels_Eq p)
theorem unramifiedOfTrivialVertexKernels_holds₄ : LevelExtensionStatement p :=
  Un.unramifiedOfTrivialVertexKernels_of_riemannHurwitz₂ p (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p) (levelKernelGroups_holds p) (levelNodeIffTree_holds p) (exists_alive_vertex_holds p) (invertedEdgeVanishes_holds₂ p) (level_identification_holds p) (riemannHurwitzFormula_holds₂ p)
theorem towerComparison_holds₂ : TowerComparison p :=
  TowerComparison₃.towerComparison_of_levelKernelGroups₂ p (LevelTreeComparison.Tw.tw_Tr p) (NodalSurfaceGroup.nodalTheoremClosed_holds p) (ProPCurveIsomorphisms.place_stabilisers_holds p) (level_proP_extension_holds p) (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p) (levelKernelGroups_holds p) (invertedEdgeVanishes_holds₂ p) (stabiliser_fields_holds p) (closedGroupLevels_Eq p) (level_identification_holds p)
theorem closedSurfaceLevels_KC_holds : VertexOverVertexKernels p :=
  TowerComparison₃.kernel_comparison_of_towerComparison p (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p) (twistedConjugationAction_holds₃ p) (level_identification_holds p) (towerComparison_holds₂ p)
theorem treeComparison_holds₂ : TreeComparison p :=
  LevelComparisonAssembly.as_cmp p (invertedEdgeVanishes_holds₂ p) (level_identification_holds p) (closedSurfaceLevels_KC_holds p) (closedGroupLevels_Ch2 p)
theorem node_of_alive_edge_holds : AliveEdgeGivesNode p :=
  ProPQuotientInvariants.node_of_alive_edge_of_levelTrees p (proP_quotient_invariants_holds p) (level_proP_extension_holds p) (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p)
theorem nodeBelowLevel_holds : NodeBelowLevel p :=
  ProPQuotientInvariants.nu_below p (proP_quotient_invariants_holds p) (levelNodeIffTree_holds p) (oneCuspOpenSubgroup_holds₂ p) (exists_alive_vertex_holds p) (node_of_alive_edge_holds p)
theorem nodeAboveLevel_holds : NodeAboveLevel p :=
  Un.nodeAboveLevel_of_dichotomy p (levelTrees_holds₂ p) (oneCuspOpenSubgroup_holds₂ p) (levelKernelGroups_holds p) (twistedConjugationAction_holds₃ p) (normalizerNoPTorsion_holds p) (levelNodeIffTree_holds p) (closedGroupLevels_Fld1 p) (vertexStabilizerImageDichotomy_holds p) (node_of_alive_edge_holds p)

end AbsoluteGrothendieck.ClosedGroupLevels
