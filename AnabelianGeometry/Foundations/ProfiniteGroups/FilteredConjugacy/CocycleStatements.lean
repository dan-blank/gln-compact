import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.FilteredConjugacy.Defs

namespace PadicSections
namespace G

def IsAdditiveActionCocycle {P M : Type} [Group P] [AddCommGroup M] (act : P → M →+ M) (c : P → M) : Prop :=
  ∀ x y, c (x * y) = c x + act x (c y)

end G
end PadicSections
