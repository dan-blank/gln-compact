import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G

open PadicSections.B

variable {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L'] [Algebra k' L']

def PlaceLiesOver₂ {L₁ : Type} [Field L₁] [Algebra L L₁] [Algebra k L₁] (V₁ : HPlace k L₁) (V : HPlace k L) :
    Prop :=
  ∀ f : L, f ∈ V.1 ↔ algebraMap L L₁ f ∈ V₁.1

end G
end PadicSections
