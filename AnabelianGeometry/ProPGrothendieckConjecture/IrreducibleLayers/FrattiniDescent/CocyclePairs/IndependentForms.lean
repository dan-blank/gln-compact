import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.InducedAction
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.PowerSeriesRoots

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
section
variable {V R : Type} [Group V] [CommRing R] {χ ψ : V →* R} {v c b : V → R}
theorem y1_cm (f : V →* R) (s t : V) : f (s * t * s⁻¹ * t⁻¹) = 1 := by
  rw [map_mul, map_mul, map_mul, mul_right_comm (f s), ← map_mul, mul_assoc, ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one, one_mul]
end
variable {h : ℕ} (o : Fin h)
end ProPGrothendieck.IR
