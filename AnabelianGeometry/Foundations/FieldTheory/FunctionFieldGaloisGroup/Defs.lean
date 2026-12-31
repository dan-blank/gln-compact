import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

variable (p : ℕ) (E A : Type) [Field E] [Field A] [Algebra E A]

abbrev GaloisClosureAutGroup := A ≃ₐ[E] A

def IsFrobeniusPeriodicConstant (a : A) : Prop := ∃ n : ℕ, 1 ≤ n ∧ a ^ (p ^ n) = a

variable {E A}

def IsConjugateAdicPower (r : ℕ) [Fact r.Prime] (x y : GaloisClosureAutGroup E A) (a : ℤ_[r]) : Prop :=
  ∀ (N : ℕ) (b : A), (x ^ (r ^ N)) b = b → (x ^ (r ^ N)) (y.symm b) = y.symm b →
    (y * x * y⁻¹) b = (x ^ (PadicInt.appr a N)) b

end G
end PadicSections
