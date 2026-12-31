import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceAndFreeGroups.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows

noncomputable section
namespace ProPGrothendieck.SurfaceGroupCocycleLayers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves
open scoped Pointwise
def ForallTopologicalGroupsOfType (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [TotallyDisconnectedSpace Q], p ≠ 2 → IsSurfaceOrFreeGroup p Q → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → T p Q
def TorsionFreeNonabelianGroupStatement : Prop := ForallTopologicalGroupsOfType fun p _ Q _ _ => (∀ d : Q, IsOfFinOrder d → d = 1) ∧ (∃ a b : Q, a * b ≠ b * a) ∧ ∃ (Y : ClosedProPSurfaceGroup p) (_ : NodalCurveWithGroup p Y.Q Y.g) (ι : Q →* Y.Q) (ρ : Y.Q →* Q), Continuous ι ∧ Continuous ρ ∧ ∀ a, ρ (ι a) = a
end ProPGrothendieck.SurfaceGroupCocycleLayers
