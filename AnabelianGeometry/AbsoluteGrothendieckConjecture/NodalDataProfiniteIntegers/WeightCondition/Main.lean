import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.LevelVertices
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.SmallOpenSubgroupMarking
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.CoveringFlagsCusps
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.VertexCurvesEdgeGroups
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.HodgeTateWeights.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.NodeExhaustion.FiniteOrbits
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.NodeExhaustion.TreeStabilisers
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.NodalInstances.MarkedExtensionsWithNode
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.CoveringVertexEdgeImages
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Main

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj HasFiniteConjClassOrbit)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll MkAll cu IsOpenNormalInExtension Quo QuotientIsMarkedExtension IsQuotE ListsCuspDoubleCosets Img Up)
open AbsoluteGrothendieck.LevelTreeComparison (cj Op HasFiniteNormaliserOrbit)
open AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
open AbsoluteGrothendieck.ProfiniteNodalTheorem (Nod WeightConditionAtOpenSubgroup)
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] {π : E →* Γ}

theorem isClosed_conj_and_image_covers {A X : Subgroup E} (h1 : IsClosed (X : Set E)) (h2 : X.map π = A.map π) (f : π.ker) :
    IsClosed (cj (f : E) X : Set E) ∧ ∀ a ∈ A, ∃ s ∈ cj (f : E) X, π s = π a := by
  refine ⟨(h1.isCompact.image (IsTopologicalGroup.continuous_conj (f : E))).isClosed, fun a ha => ?_⟩
  obtain ⟨s, s1, s2⟩ := h2.ge ⟨a, ha, rfl⟩
  exact ⟨_, mul_mul_inv_mem_conjSubgroup _ s1, by rw [map_mul, map_mul, map_inv, show π f = 1 from f.2, s2]; group⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
