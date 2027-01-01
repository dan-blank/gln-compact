import ArtinConjecture.SolubleLayers.ZetaCocycles.Identities
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.UniversalTwists
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompletedLocalRing
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData

noncomputable section

namespace ArtinSoluble.Z

open Filter Ultra Topology Iwasawa IsLocalRing

variable {p : ℕ} [Fact p.Prime] {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G]
  {B : Base p} {L : LimitField p} {π : ℕ → Form} {S : Set (Place p)} {star : Bool}
  {η : L.toSubgroup →ₜ* ℤ_[p]ˣ} {γ : L.toSubgroup →ₜ* G} {X : Family B L A}

theorem norm_ofPadicInt_le_one (a : ℤ_[p]) : ‖ofZp p a‖ ≤ 1 :=
  ((norm_const _).trans (norm_algebraMap' ℂ_[p] (a : ℚ_[p]))).trans_le a.2

variable [IsLocalRing A] [PComplete p A]

variable [Algebra ℤ_[p] A]

end ArtinSoluble.Z
