import Mathlib
namespace ArtinAllFields.GaloisLifts.TwistRingValuations
open Ideal
variable {P N : Type} [CommRing P] [CommRing N] [IsDomain N] (π : P →+* N) (ϖ : N)

def fil (k : ℕ) : Ideal P := (span {ϖ ^ k}).comap π

variable {π ϖ} {k l : ℕ} {f g y β Ξ : P}

theorem mem_eq {I : Ideal P} (h : f ∈ I) (e : g = f) : g ∈ I := e ▸ h

end ArtinAllFields.GaloisLifts.TwistRingValuations
