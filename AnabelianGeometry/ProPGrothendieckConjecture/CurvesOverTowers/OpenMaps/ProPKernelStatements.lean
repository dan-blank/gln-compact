import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Graphs
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.PointValues
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainStatements.BoundedLocalDegrees
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceAndFreeGroups.InertiaImageStatements

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.K
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} (A : CurveWithCusps X) (A' : CurveWithCusps X') (R : Subgroup (X.Au × X'.Au)) (D : CurveWithCusps X)
def ProPQuotientKernel₂ : Subgroup X.Au := sInf {H | A.IsCoveringGroup H ∧ (H.subgroupOf A.J).Normal ∧ ∃ e, H.relIndex A.J = p ^ e}
variable {Q : Type} [Group Q] [TopologicalSpace Q] (a : HyperbolicCurves.Cu X Q)
end
def InertiaNontrivialAtCusp : Prop := ForallCurvesWithCusps fun _ _ X A => ∀ D : CurveWithCusps X, D.IsHyperbolic₂ → A.J ≤ D.J → ∀ V ∈ D.C, ∃ s ∈ A.J, s • V = V ∧ s ∉ ProPQuotientKernel₂ D
end ProPGrothendieck.CurvesOverTowers.K
