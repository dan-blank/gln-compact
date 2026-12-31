import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.MarkedGraphOfGroups
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
def GraphOfClosedGroup : Prop := SO.ForallSurfaceGroups fun p _ Y => ∀ (K Ω E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group E] [TopologicalSpace E] [Pf E] (X : Mx (cy p K Ω) Y.g 0 Y.Q E) ι, X.S.a = Y.a → X.S.b = Y.b →
  G.TripodAuxCondition X ι → ∀ y ≠ 1, @ClassPreservedAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X ι {} y → ∃ (k : ℕ) (G : CuspidalGraphOfGroups Y.Q k 0) (α : E →* MulAut Y.Q), 0 < k ∧ G.Good p (AbsoluteGrothendieck.NodalSurfaceGroup.nl _) Y.g ∧ G.Rig ∧ (∀ e q, X.j (α e q) = e * X.j q * e⁻¹) ∧ ∀ v, IsLocalCurveAction X ι (MarkedSurfaceGroups.VertexEdgeMarkGroups G v) Subtype.val
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
