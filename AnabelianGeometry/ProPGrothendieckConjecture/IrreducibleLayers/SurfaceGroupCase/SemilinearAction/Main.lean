import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.Coordinates
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem tt_x0 {I R : Type} [CommRing R] [Nontrivial R] (i : I) : (X i : MvPowerSeries I R) ≠ 0 := fun o => by simpa using congrArg (coeff (.single i 1)) o
abbrev ttR (p : ℕ) [Fact p.Prime] (h : ℕ) : Type := MvPowerSeries (Option (Fin h ⊕ Fin h)) ℤ_[p]
end ProPGrothendieck.IR
