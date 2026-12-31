import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part10
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
variable {p : ℕ} [Fact p.Prime]
variable {Q : Type} [Group Q] [TopologicalSpace Q]
variable [IsTopologicalGroup Q] [CompactSpace Q] {J : Set Q}
variable {X : ClosedCurveField p} {M L : IntermediateField (Qb p) X.Ω} {h : ProPGrothendieck.Ge M →* Q} {C} (G : IsProPCurveGroup p C h)
def inF (h : ProPGrothendieck.Ge M →* Q) (l : TowerLevels₃.ProPLevel p J) (k : ProPGrothendieck.Ge L →* l.Y.Q) : Prop := (∀ z, z ∈ L ↔ ∀ u, h u ∈ l.O → u.1 z = z) ∧ IsProPCurveGroup p ∅ k ∧ ∀ (u : ProPGrothendieck.Ge M) (v : ProPGrothendieck.Ge L) m, (∀ z, u.1 z = v.1 z) → l.q ⟨h u, m⟩ = k v
variable {l : TowerLevels₃.ProPLevel p J} {k : ProPGrothendieck.Ge L →* l.Y.Q} (F : inF h l k)
include F
include G
end ProPGrothendieck.CurveTowers.A
