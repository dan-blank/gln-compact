import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.Reduction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.Conclusion
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.Freeness
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.Top
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem connectingMapJumps_holds : ConnectingMapJumps p := ConnectingMap.connectingMapJumps_holds₂ p
theorem freenessStep_holds : FreenessStep p := FreeFundamentalGroup.fr_free_main p
theorem vertexRelation_holds : RelationStatement p :=
  VertexRelation.vertexRelation_of_existsRepresentatives p (connectingMapJumps_holds p) (crossingHomNeZero_holds p) (FreeFundamentalGroup.fr_prim_main p) (treeForOpenNormalSubgroup_holds p) (EffectiveTreeProperty.tr_reps_main p)
theorem vertexGroupsMarkedByEdges_holds : VertexGroupsMarkedByEdges p := vertexGroupsMarkedByEdges_of_jumps_of_freeness p (connectingMapJumps_holds p) (vertexRelation_holds p) (freenessStep_holds p)
theorem actsOnReducedProPTree_holds : ActsOnReducedProPTree p := actsOnReducedProPTree_of_vertexGroupsMarkedByEdges p (vertexGroupsMarkedByEdges_holds p)
theorem graphOfGroupsPairedFlags_holds : GraphOfGroupsPairedFlags p := graphOfGroupsPairedFlags_of_vertexGroupsMarkedByEdges p (vertexGroupsMarkedByEdges_holds p)
theorem graphOfGroupsVertexTheorem_holds : GraphOfGroupsVertexTheorem p := z1v_of p (graphOfGroupsPairedFlags_holds p)
end
end AbsoluteGrothendieck.ProPTreeDecomposition.Top
