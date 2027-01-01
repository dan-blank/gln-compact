import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OuterActionOfCurve
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.DecompositionGroupClosed
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp Dbl)
structure MarkedGroupWithDouble (p : ℕ) [Fact p.Prime] where
  Q : Type
  [q1 : Group Q] [q2 : TopologicalSpace Q] [q3 : IsTopologicalGroup Q] [q4 : CompactSpace Q] [q5 : T2Space Q] [q6 : TotallyDisconnectedSpace Q]
  (g n : ℕ)
  (a b : Fin g → Q)
  x : Fin (n + 1) → Q
  u : Fin (n + 1) → Multiplicative ℤ_[p] →* Q
  Y : ClosedProPSurfaceGroup p
  (i i' : Q →* Y.Q)
  r : Y.Q →* Q
  t : Fin (n + 1) → Y.Q
  o : Fin (n + 1)
  pro : ProP p Q
  mk' : MarkSys p a b x
  lop : ∀ c, Continuous (u c) ∧ u c (.ofAdd 1) = x c
  dbl : Dbl p x (tp Y.a) (tp Y.b) i i' r t o
  one : n = 0 → ∀ l l', SecondMomentDistributions.IsHom p ⊤ l → SecondMomentDistributions.IsHom p ⊤ l' → (∀ z, l (i' z) = 0) → SecondMomentModules.om p (tp Y.a) (tp Y.b) l l' = ∑ k, (l (i (a k)) * l' (i (b k)) - l (i (b k)) * l' (i (a k)))
attribute [instance] MarkedGroupWithDouble.q1 MarkedGroupWithDouble.q2 MarkedGroupWithDouble.q3 MarkedGroupWithDouble.q4 MarkedGroupWithDouble.q5 MarkedGroupWithDouble.q6
section
variable {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p)
def MarkedGroupWithDouble.RaisesMarksToPower (k : MulAut M.Q) (v : ℤ_[p]ˣ) (τ : Fin (M.n + 1) → M.Q) : Prop := Continuous k ∧ ∀ c, k (M.x c) = τ c * M.u c (.ofAdd v) * (τ c)⁻¹
variable {E E' : Type} [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] (j : M.Q →* E) (κ : E →* MulAut M.Q) (χ : E → ℤ_[p]ˣ) (j' : M.Y.Q →* E') (κ' : E' →* MulAut M.Y.Q) (m : E →* E')
variable (r : E → padicAbsGaloisGroup p) {ι : Type} [Fintype ι] (ρ : E → Matrix ι ι ℚ_[p])
end
def DoubleExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] g n (a b : Fin g → Q) (x : Fin (n + 1) → Q),
  p ≠ 2 → ProP p Q → MarkSys p a b x → ∃ (Y : ClosedProPSurfaceGroup p) (i i' : Q →* Y.Q) (r : _) (t : _) (o : _), Dbl p x (tp Y.a) (tp Y.b) i i' r t o ∧ (n = 0 → ∀ l l', SecondMomentDistributions.IsHom p ⊤ l → SecondMomentDistributions.IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
    SecondMomentModules.om p (tp Y.a) (tp Y.b) l l' = ∑ k, (l (i (a k)) * l' (i (b k)) - l (i (b k)) * l' (i (a k))))
def P0 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → isBasePointData (.id (padicAbsGaloisGroup p)) ⊤ (· = 1)
end ProPGrothendieck.MarkedSurfaceGroups
