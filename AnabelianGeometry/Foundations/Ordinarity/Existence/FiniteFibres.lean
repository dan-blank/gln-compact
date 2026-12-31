import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.TraceStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

def FunctionFieldImperfect : Prop :=
  ∀ (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharP k q],
    q.Prime → IsFunField k F → ∃ x : F, ∀ y : F, y ^ q ≠ x

end O
end PadicSections
