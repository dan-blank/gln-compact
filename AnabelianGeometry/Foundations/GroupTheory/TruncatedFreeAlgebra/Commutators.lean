import Mathlib

noncomputable section

open Classical
open scoped commutatorElement

namespace PadicSections
namespace G

variable {R : Type} [CommRing R] {X : Type}

local notation "TT" => MonoidAlgebra R (FreeMonoid X)

end G
end PadicSections
