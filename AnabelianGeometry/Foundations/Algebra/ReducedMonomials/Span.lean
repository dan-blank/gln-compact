import Mathlib

namespace PadicSections
namespace G

variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

def reducedMonomialSpan (p n : ℕ) (c : Fin n → S) : Submodule k S :=
  Submodule.span k (Set.range fun e : Fin n → Fin p => ∏ i, c i ^ (e i : ℕ))

end G
end PadicSections
