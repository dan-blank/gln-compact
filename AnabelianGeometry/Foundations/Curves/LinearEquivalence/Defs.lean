import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def IsReducedDivisor₂ (D : HDiv k F) : Prop := ∀ V, D V = 1 ∨ D V = -1 ∨ D V = 0

end

structure DisjointReducedDivisorNormalForm (l : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] where
  E : ℕ → HDiv k F
  red : ∀ c, IsReducedDivisor₂ (E c)
  deg0 : ∀ c, (E c).deg = 0
  disj : ∀ c c' V, c ≠ c' → E c V ≠ 0 → E c' V = 0
  range : ∀ c, (c = 0 ∨ l < 2 * c) → E c = 0

end G
end PadicSections
