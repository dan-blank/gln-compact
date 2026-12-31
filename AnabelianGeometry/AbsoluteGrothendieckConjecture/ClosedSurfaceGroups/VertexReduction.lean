import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.GraphOfGroupsReduction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.Reduction
namespace AbsoluteGrothendieck.ClosedSurfaceGroups
open AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProPTreeDecomposition.Top
variable (p : ℕ) [Fact p.Prime]

theorem stableClassGraphOfGroups_of_vertexGroups (hV : VertexGroupsMarkedByEdges p) : StableClassGraphOfGroups p :=
  stableClassGraphOfGroups_of_tree_properties p (existsTreeNoPartCoboundary_holds p) (EffectiveTreeProperty.tr_reps_main p) hV (EffectiveTreeProperty.tr_conn_main p) (EffectiveTreeProperty.tr_pert_main p)
    (fixesTwoVerticesFixesEdge_holds p) (nearOneKeepsStabilisers_holds p) (crossingHomNeZero_holds p)

theorem conditionDAtCuspsGaloisExtension_of_vertexGroups (hV : VertexGroupsMarkedByEdges p) : ConditionDOfWAtCuspsGaloisGroupExtension p :=
  conditionDAtCuspsGaloisExtension_of_cusps p (AbsoluteGrothendieck.TruncatedMagnusSeries.Top.conditionDOfWAtCusps_of_vertexTheorem p (z1v_of p (graphOfGroupsPairedFlags_of_vertexGroupsMarkedByEdges p hV)))

end AbsoluteGrothendieck.ClosedSurfaceGroups
