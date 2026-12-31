import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

section
variable {K : Type} [Field K] (q : ℕ) (y : K)

def IsPowerBasisOverPowers : Prop :=
  (∀ x : K, ∃ c : Fin q → K, x = ∑ i, c i ^ q * y ^ (i : ℕ)) ∧
  ∀ c : Fin q → K, ∑ i, c i ^ q * y ^ (i : ℕ) = 0 → ∀ i, c i = 0

variable {q y}

variable (hfr : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q)
include hfr

end

end Hzk
end G
end PadicSections
