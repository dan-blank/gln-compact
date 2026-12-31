import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace NewtonIdentityPowerSums

open Finset

variable {K : Type} [Field K] (v : AddValuation K (WithTop ℚ))

def es {r : ℕ} (a : Fin r → K) (k : ℕ) : K := (Finset.univ.val.map a).esymm k

def ps {r : ℕ} (a : Fin r → K) (i : ℕ) : K := ∑ j, a j ^ i

end NewtonIdentityPowerSums
end G
end PadicSections
