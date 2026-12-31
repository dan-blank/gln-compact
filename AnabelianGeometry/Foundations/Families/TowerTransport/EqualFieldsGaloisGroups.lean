import Mathlib
import AnabelianGeometry.Foundations.Families.TowerTransport.EqualIntermediateFields

noncomputable section

namespace PadicSections
namespace G
namespace EqualFieldGaloisCast

open EqualIntermediateFieldCast

variable {L A : Type} [Field L] [Field A] [Algebra L A]

def ta {T1 T2 : IntermediateField L A} (h : T1 = T2) : T1 ≃ₐ[L] T2 :=
  { tc h with commutes' := fun _ => rfl }

@[simp] theorem coe_fieldAlgCast {T1 T2 : IntermediateField L A} (h : T1 = T2) (x : T1) : ((ta h x : T2) : A) = x := rfl

end EqualFieldGaloisCast
end G
end PadicSections
