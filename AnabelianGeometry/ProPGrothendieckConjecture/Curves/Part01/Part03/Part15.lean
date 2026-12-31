import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {Q : Type} [Group Q] {h : ProPGrothendieck.Ge M →* Q}
variable [TopologicalSpace Q] [IsTopologicalGroup Q] {C} (G : IsProPCurveGroup p C h)
omit [IsTopologicalGroup Q] in
theorem LayerWithFilledCusps.le (l : LayerWithFilledCusps h) : M ≤ l.L := fun z m => (l.lk.1 z).2 fun u _ => u.1.commutes ⟨z, m⟩
include G
end ProPGrothendieck.CurveTowers.A
