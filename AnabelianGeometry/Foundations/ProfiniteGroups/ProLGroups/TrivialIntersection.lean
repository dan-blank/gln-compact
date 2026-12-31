import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

noncomputable section

namespace PadicSections
namespace G

open scoped BigOperators

def IteratedRightDifference {G : Type} [Group G] {M : Type} [AddCommGroup M] (φ : G → M) : List G → G → M
  | [] => φ
  | h :: hs => fun g => IteratedRightDifference φ hs (g * h) - IteratedRightDifference φ hs g

end G
end PadicSections
