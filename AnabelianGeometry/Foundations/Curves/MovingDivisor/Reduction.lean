import Mathlib
import AnabelianGeometry.Foundations.Curves.MovingDivisor.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def FunFieldHasPlace : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsFunField k F → Nonempty (HPlace k F)

end G
end PadicSections

end
