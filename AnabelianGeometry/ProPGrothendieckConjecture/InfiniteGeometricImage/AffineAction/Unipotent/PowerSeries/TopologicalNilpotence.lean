import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Derivations
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Polynomial.Radical

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Finset
section
variable {M : Type} [AddCommGroup M] (v : AddMonoid.End M) {D : Subring (AddMonoid.End M)} {a b : AddMonoid.End M} {x : M}
variable (D) in
def Cv : Prop := v ∈ D ∧ ∀ a ∈ D, Commute a v ∧ ∀ b ∈ D, ∃ c ∈ D, a * b = b * a + v * c
variable {v}
variable (H : Cv v D) (ma : a ∈ D) (mb : b ∈ D)
include H ma mb
end
section
open PowerSeries
variable {Y S : Type} [CommRing S] {x : Y → S⟦X⟧}
abbrev sc (Y : Type) {S : Type} [CommRing S] := Module.toAddMonoidEnd S⟦X⟧ (Y → S⟦X⟧)
end
end ProPGrothendieck.SO.A.U
