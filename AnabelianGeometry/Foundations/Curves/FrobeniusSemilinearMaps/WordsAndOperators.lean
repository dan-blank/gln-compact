import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.Hypotheses

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

open Polynomial

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt]

def DigitwiseSubsetLetter (Si : Finset k0) (fd r : ℕ) : Type :=
  {l : Fin fd → Finset Si // ∀ j, (l j).card = r ∨ (l j).card + 1 = r}

variable {Si : Finset k0} {fd r : ℕ}

open Classical in
def dg (p : ℕ) (a : Si) (l : DigitwiseSubsetLetter Si fd r) : ℕ :=
  (p - 1) * ∑ j : Fin fd, if a ∈ l.1 j then p ^ (j : ℕ) else 0

end InverseFrobeniusLinearOrders
end G
end PadicSections
