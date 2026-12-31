import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries Matrix
open scoped MvPowerSeries.WithPiTopology
def symplecticRotation {A : Type} [CommRing A] {g : ℕ} (x : Fin g ⊕ Fin g → A) : Fin g ⊕ Fin g → A := Sum.elim (fun i => -x (.inr i)) fun i => x (.inl i)
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
variable {L} {o : Subring (PadicAlgCl p)} (Φ : UniversalCharacter₂ L o)
variable [Pf E] (J : L.O → Fin (L.h + 2) ⊕ Fin (L.h + 2) → MvPowerSeries (Fin L.d) o)
variable {J}
variable (j1 : ∀ z, IsContinuousCocycle₃ Φ.θ z → ∀ x, z x = ∑ i, J x i * z (L.z i)) (z1 : ∀ v, symplecticRotation (Φ.θ ∘ L.z - 1) ⬝ᵥ v = 0 ↔ ∃ z, IsContinuousCocycle₃ Φ.θ z ∧ z ∘ L.z = v)
include j1
include z1
omit j1 z1
end ProPGrothendieck.MarkedExtensions₂.B
