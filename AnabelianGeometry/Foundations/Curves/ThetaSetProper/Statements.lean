import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator
import AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def DivisorOfPlaces {n : ℕ} (z : Fin n → HPlace k F) : HDiv k F := ∑ j, Finsupp.single (z j) 1

end G

end PadicSections

end
