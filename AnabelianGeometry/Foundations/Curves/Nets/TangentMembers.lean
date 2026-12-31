import AnabelianGeometry.Foundations.Curves.PlaneNets.BihomogeneousPrime
import AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

variable (k F) in
def DivisorUnique : Prop := IsFunField k F → ∀ (f : F) (D D' : HDiv k F),
  IsDivOf k F f D → IsDivOf k F f D' → D = D'

end G
end PadicSections
