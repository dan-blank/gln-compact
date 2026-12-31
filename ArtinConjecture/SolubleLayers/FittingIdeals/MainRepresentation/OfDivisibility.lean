import ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.ContinuousLifts
import ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Shear

import ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.PrimitiveMeasures

namespace ArtinSoluble.R.Main

open IsLocalRing Iwasawa Topology

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} {S : Set (Place p)}

section Untwist

variable {Λ A G Γ : Type} [CommRing Λ] [IsLocalRing Λ] [PComplete p Λ] [CommRing A] [IsLocalRing A] [PComplete p A]
  [IsAdicComplete (maximalIdeal A) A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup Γ]
  [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

theorem mem_maximalIdeal_of_aug {x : Iwasawa Λ G} (h : aug Λ G x = 0) : x ∈ maximalIdeal (Iwasawa Λ G) :=
  fun hu => by simpa [h] using hu.map (aug Λ G)

end Untwist

end ArtinSoluble.R.Main
