import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowersStatements

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
abbrev FreeGeneratorIndex (h : ℕ) : Type := Fin (h + 1)
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Set (Q → Q)) (O : Subgroup Q)
abbrev FreePowerSeriesRing (h : ℕ) : Type := MvPowerSeries (FreeGeneratorIndex h) ℤ_[p]
variable {p O} {h : ℕ} (x : FreeGeneratorIndex h → O) (χ : O →* FreePowerSeriesRing p h)
end
end ProPGrothendieck.IR.LogKillsPowerClasses
