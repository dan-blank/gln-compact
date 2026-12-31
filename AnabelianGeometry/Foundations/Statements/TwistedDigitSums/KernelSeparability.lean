import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace TwistedDigitSums

open Finset

def dg (l p b : ℕ) (a : ZMod (l ^ b)) : ℕ :=
  ((a * (p : ZMod (l ^ b))⁻¹).val * p) / l ^ b

end TwistedDigitSums
end G
end PadicSections
