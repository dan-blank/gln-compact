import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.TowerAssembly

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem continuous_action_of_conj_embedding {Q E : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {j : Q →* E} {κ : E →* MulAut Q}
    (cj : Continuous j) (ij : Function.Injective j) (h : ∀ e q, j (κ e q) = e * j q * e⁻¹) : Continuous fun x : E × Q => κ x.1 x.2 :=
  (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, h]; fun_prop)
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
