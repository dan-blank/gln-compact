import Mathlib
import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.DivisorFunction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def UnitHasPowerNearOne : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (b : PadicAlgCl l), ‖b‖ = 1 → ∃ r : ℕ, 0 < r ∧ ‖b ^ r - 1‖ < 1

end FunctionFieldLFunctionRoots
end G
end PadicSections
