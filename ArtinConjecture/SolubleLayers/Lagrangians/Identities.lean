import ArtinConjecture.SolubleLayers.Lagrangians.WickSystems
namespace ArtinSoluble.T
open Finset
variable {ι A : Type} [CommRing A]

abbrev red (n : ℕ) : A →+* A ⧸ Ideal.span {(n : A)} := Ideal.Quotient.mk _

variable [LinearOrder ι]

end ArtinSoluble.T
