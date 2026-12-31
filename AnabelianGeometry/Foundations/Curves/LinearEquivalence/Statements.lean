import Mathlib
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.Defs

namespace PadicSections
namespace G

open B

def PrincipalDivisorDegreeZeroAlgClosed : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ D ∈ Prin k F, D.deg = 0

end G
end PadicSections
