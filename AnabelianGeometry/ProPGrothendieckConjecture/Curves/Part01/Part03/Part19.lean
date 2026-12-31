import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part17
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part18
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.WeightsPermuted

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology MvPowerSeries ProPGrothendieck.IR
open scoped MvPowerSeries.WithPiTopology commutatorElement
section
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {r : ℕ} {x : Fin (r + 2) → V} (fe : IsFreeProPOn₂ p x)
include fe
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
omit fe in
def universalCharacterCocycles (x : Fin (r + 2) → V) (χ : V →* MvPowerSeries (Fin (r + 2)) ℤ_[p]) (d : Fin (r + 2) → V → MvPowerSeries (Fin (r + 2)) ℤ_[p]) : Prop :=
  Continuous χ ∧ (∀ i, χ (x i) = 1 + X i) ∧ (∀ y z, (∀ l : HomSpace p V, l z = l y) → χ z = χ y) ∧ ∀ j, d j ∈ ContinuousTwistedCocycles χ ∧ ∀ i, d j (x i) = if i = j then 1 else 0
variable {χ d} (u : universalCharacterCocycles (p := p) x χ d)
include u
end
end ProPGrothendieck.CurveTowers.A
