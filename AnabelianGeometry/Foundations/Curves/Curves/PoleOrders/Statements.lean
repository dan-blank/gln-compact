import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.Statements

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def RegularEverywhereConstant : Prop :=
  ∀ (L : Type u) [Field L] (FL : Type u) [Field FL] [Algebra L FL], IsFunField L FL →
    ∀ f : FL, (∀ V : HPlace L FL, f ∈ V.1) → f ∈ Set.range (algebraMap L FL)

def AlgebraicOverTranscendental : Prop :=
  ∀ (L : Type u) [Field L] (FL : Type u) [Field FL] [Algebra L FL], IsFunField L FL →
    ∀ x : FL, Transcendental L x → Algebra.IsAlgebraic (IntermediateField.adjoin L {x}) FL

end V
end PadicSections
