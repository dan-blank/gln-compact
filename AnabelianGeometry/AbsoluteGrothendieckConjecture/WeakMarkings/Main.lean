import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchedTower.Existence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.CuspReduction.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProductReduction.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.VertexStabilisers.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.NodalSurfaceGroups.Main

namespace AbsoluteGrothendieck.WeakMarkings
variable (p : ℕ) [Fact p.Prime]

theorem towerHasBranchPoint_holds : U.L1.TowerHasBranchPoint p := U.BranchedTower.towerHasBranchPoint_holds₄ p
theorem weakMarkings_SplT : U.BranchPointGivesCyclotomic p := U.BranchPointCharacter.branchPointGivesCyclotomic_holds p
theorem weakMarkings_LocS : U.CyclotomicNearOneOfManyCusps p 1 := U.CuspReduction.two_cusps_to_one_reduction p (U.cyclotomicNearOneOfManyCusps_two p (U.CrossedProductTowers.galoisTheoryStatement_holds₃ p) (towerHasBranchPoint_holds p) (weakMarkings_SplT p))
theorem weakHypothesesSuffice_holds₂ : WeakStatement p := CrossedProductReduction.weakHypothesesSuffice_of_local_section p (weakMarkings_LocS p)
theorem nodeGivesChiOnH2_holds : NodeGivesChiOnH2 p := VertexStabilisers.nodeGivesChiOnH2_of_weakHypothesesSuffice p (weakHypothesesSuffice_holds₂ p)
theorem nodalTheoremProfinite_holds₂ : NodalTheoremProfinite p := NodalSurfaceGroups.profinite_nodal_theorem_of_chi_on_h2 (nodeGivesChiOnH2_holds p)
theorem smoothXorGraphFromWeights_holds : CharacterOnH2FromWeights.SmoothXorGraphFromWeights p := NodalSurfaceGroups.smoothXorGraphFromWeights_of_nodeGivesChiOnH2 (nodeGivesChiOnH2_holds p)

end AbsoluteGrothendieck.WeakMarkings
