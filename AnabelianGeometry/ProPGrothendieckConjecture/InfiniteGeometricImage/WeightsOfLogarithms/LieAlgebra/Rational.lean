import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Module Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {n : ℕ} (ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p])
instance gm_fd : FiniteDimensional ℚ_[p] (SenTheoryCharts.Mx (Fin n) ℚ_[p]) := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]))
variable {ρ}
variable (c : Continuous ρ) {D : Subgroup Z.E} (d : IsClosed (D : Set Z.E))
include c d
omit c d
end ProPGrothendieck.SO.F
