import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section

namespace PadicSections
namespace G

open B

def IsUnramifiedTowerCharacter {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) {n : ℕ}
    (ch : H →* Multiplicative (ZMod n)) : Prop :=
  ∀ (W : towerPlace k L A l S) (g : H), (g : towerGaloisGroup₂ k L A l S) ∈ twStab W → ch g = 1

end G
end PadicSections

end
