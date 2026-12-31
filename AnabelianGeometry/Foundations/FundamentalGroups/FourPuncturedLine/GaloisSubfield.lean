import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace SeparablePowerGalois

open IntermediateField Polynomial

set_option linter.unusedSectionVars false

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed L] [Algebra.IsAlgebraic k L]

def E1 (S : Set L) : IntermediateField k L :=
  separableClosure k L ⊓ normalClosure k (adjoin k S) L

end SeparablePowerGalois
end G
end PadicSections
