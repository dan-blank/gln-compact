import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.EdgeGroupDefs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.Defs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open AbsoluteGrothendieck.LevelTreeComparison (cj)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll Onto NoInclusionsBetweenVertexGroups)
def LocalGraphExists : Prop := AA fun p _ Q _ _ _ _ _ _ j κ r => ∀ g n (a b : Fin g → Q) (x : Fin n → Q), IsHyperbolicProfinitePresentation a b x → ActsOnMarksAsRootsOfUnity x j (r ·) → HasWeightsZeroOneAlong p (κ ·) r Set.univ → (n = 0 → W1 p κ r Set.univ) → ActsAsOnCurve p κ r Set.univ Set.univ (MarkInertiaGroups x) ∨
  ∃ (k : ℕ) (G : CuspidalGraphOfGroups Q (k + 1) n), HasHyperbolicVertexGroups G x ∧ G.Cnt g ∧ PresAll G ∧ (∀ N C, IsOpenCharacteristicSubgroup N → ((Mx p N C ∧ (∀ i f, C ≠ CyclicTraceOnLevel p N f (x i)) ∧ ClassFixedByOpenPart κ Set.univ N C) ↔ ∃ i f, C = CyclicTraceOnLevel p N f (G.c i))) ∧
    ∀ v, ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧ SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p Set.univ (VertexEdgeMarkGroups G v) fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e, ⇑σ = r e ∧ ∀ d, (c d).1 = κ e d
end ProPGrothendieck.MarkedSurfaceGroups
