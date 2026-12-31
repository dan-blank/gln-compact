import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ResidueCharacterOfAction

variable {R K G : Type} [CommRing R] [Field K] [Group G]
  (ρ : G →* RingAut R) (red : R →+* K) (y : ValuationSubring K)

def th (g : G) (s : R) : K := red (ρ g s) * (red s)⁻¹

open Classical in
def chi (g : G) (s : R) : IsLocalRing.ResidueField y :=
  if h : th ρ red g s ∈ y then IsLocalRing.residue y ⟨_, h⟩ else 0

end ResidueCharacterOfAction
end G
end PadicSections
