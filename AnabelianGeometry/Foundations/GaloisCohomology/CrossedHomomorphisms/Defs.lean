import Mathlib

namespace PadicSections
namespace G

section
variable {D P A : Type} [Group D] [Group P] [AddCommGroup A] [DistribMulAction D A]

def IsCrossedHomThrough (π : P →* D) (f : P → A) : Prop :=
  ∀ g h, f (g * h) = f g + π g • f h

end

end G
end PadicSections
