import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.EdgeGroups

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
section
variable (p : ℕ) [Fact p.Prime] {Q E F Ω : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] [Field F] [Field Ω] [Algebra F Ω] (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {n : ℕ}
def VertexEdgeMarkGroups {k : ℕ} (G : CuspidalGraphOfGroups Q k n) (v : Fin (G.r + 1)) : Set (Set (G.D v)) := insert {1} {H | ∃ b, G.vx b = v ∧ ∃ d ∈ G.D v, H = Subtype.val ⁻¹' Cyc (d * G.y b * d⁻¹)}
end
def LocalMarkedGraph : Prop := AA fun p _ Q _ _ _ _ _ _ _ κ r => ∀ g n (a b : Fin g → Q) (y : Fin n → Q), IsHyperbolicProPPresentation p a b y → HasWeightsZeroOneAlong p (κ ·) r Set.univ → MarksRaisedToCyclotomicPower p κ r y →
  (n = 0 → (∀ e, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp a) (tp b) (κ e) (padicCyclotomicChar (r e) : ℤ_[p]ˣ)) ∧ ∃ z, MaxCyc z ∧ HasFiniteOrbitUnder κ Set.univ z) → ∃ (k : ℕ) (G : CuspidalGraphOfGroups Q k n), G.Good p y g ∧
    (∀ z, MaxCyc z → z ∉ Cusp y → (HasFiniteOrbitUnder κ Set.univ z ↔ ∃ i, ConjCyc (G.c i) z)) ∧ ∀ v, ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧
      SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (VertexEdgeMarkGroups G v) fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e, ⇑σ = r e ∧ ∀ d, (c d).1 = κ e d
def EdgePreservingMapsActOnGraph : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] g n k (a b : Fin g → Q) (y : Fin n → Q) (G : CuspidalGraphOfGroups Q k n),
  p ≠ 2 → IsHyperbolicProPPresentation p a b y → G.Good p y g → G.Rig ∧ ∀ φ : MulAut Q, Continuous φ → (∀ c, ConjCyc (y c) (φ (y c))) → (∀ i, (∃ l, ConjCyc (G.c l) (φ (G.c i))) ∧ ∃ l, ConjCyc (G.c l) (φ⁻¹ (G.c i))) →
    ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G φ u I
end ProPGrothendieck.MarkedSurfaceGroups
