import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements
import AnabelianGeometry.Foundations.Ordinarity.Automorphisms.CanonicalClassInvariant

universe u

namespace PadicSections
namespace O
open PadicSections.B

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private noncomputable def Tr (C P : KaehlerDifferential k F →+ KaehlerDifferential k F) (s : ℕ) (a : F)
    (D : HDiv k F) (S : Finset (HPlace k F)) (j : ℕ) (x : F) : k :=
  DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P s a (x • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S)

end

end O
end PadicSections
