import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TrivialIntersection

noncomputable section

namespace PadicSections
namespace G
namespace GroupAlgebraDifferences

open MonoidAlgebra

variable {l : ℕ} {Q : Type} [Group Q]

def lin (f : Q → ZMod l) : MonoidAlgebra (ZMod l) Q →+ ZMod l :=
  MonoidAlgebra.liftNC (AddMonoidHom.id (ZMod l)) f

def pr {G : Type} [Group G] (π : G →* Q) (hs : List G) : MonoidAlgebra (ZMod l) Q :=
  (hs.map fun h => of (ZMod l) Q (π h) - 1).prod

end GroupAlgebraDifferences
end G
end PadicSections
