import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

variable (p : ℕ) (E A : Type) [Field E] [Field A] [Algebra E A]

def IsFrobeniusPeriodicConstant (a : A) : Prop := ∃ n : ℕ, 1 ≤ n ∧ a ^ (p ^ n) = a

variable {E A}

end G
end PadicSections
