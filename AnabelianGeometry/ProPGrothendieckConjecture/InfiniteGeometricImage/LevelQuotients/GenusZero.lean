import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.Fibres
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.QuotientTower
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtensionStabilizers.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedLine.IntegerPoints
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.OneRelatorUniversalProperty

noncomputable section
namespace ProPGrothendieck.SO.M
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble Multiplicative
variable {p : ℕ} [Fact p.Prime] {Q R : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
theorem map_mem_cyc_map₃ (f : Q →* R) (c : Continuous f) {x z : Q} (m : z ∈ Cyc x) : f z ∈ Cyc (f x) :=
  Subgroup.topologicalClosure_minimal _ (t := (Cyc (f x)).comap f) (Subgroup.zpowers_le.2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers (f x)))) ((Subgroup.isClosed_topologicalClosure _).preimage c) m
variable [CompactSpace Q] [T2Space R]
variable [T2Space Q] [TotallyDisconnectedSpace Q]
variable [CompactSpace R] [TotallyDisconnectedSpace R]
end ProPGrothendieck.SO.M
