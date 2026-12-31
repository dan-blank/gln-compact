import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowersStatements

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
abbrev FreeGeneratorIndex (h : ℕ) : Type := Fin (h + 1)
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Set (Q → Q)) (O : Subgroup Q)
def IsFreeProPRankAtLeastThree {h : ℕ} (x : FreeGeneratorIndex h → Q) : Prop := 2 ≤ h ∧ ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α, ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ x = α
abbrev FreePowerSeriesRing (h : ℕ) : Type := MvPowerSeries (FreeGeneratorIndex h) ℤ_[p]
variable {p O} {h : ℕ} (x : FreeGeneratorIndex h → O) (χ : O →* FreePowerSeriesRing p h)
def IsUniversalFreeCharacter : Prop := IsOpen (O : Set Q) ∧ IsFreeProPRankAtLeastThree p x ∧ Continuous χ ∧ ∀ i, χ (x i) = 1 + X i
def IsFreeFoxVector (y : O) (α : FreeGeneratorIndex h → FreePowerSeriesRing p h) : Prop := ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : FreePowerSeriesRing p h →+* R), Continuous ev →
  ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c y = ∑ i, ev (α i) * c (x i)
end
end ProPGrothendieck.IR.LogKillsPowerClasses
