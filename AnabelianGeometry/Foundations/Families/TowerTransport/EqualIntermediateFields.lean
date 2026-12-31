import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G
namespace EqualIntermediateFieldCast

variable {L A : Type} [Field L] [Field A] [Algebra L A]

def tc {T1 T2 : IntermediateField L A} (h : T1 = T2) : T1 ≃+* T2 where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem coe_fieldCast {T1 T2 : IntermediateField L A} (h : T1 = T2) (x : T1) : ((tc h x : T2) : A) = x := rfl

@[simp] theorem tc_rfl_apply (T1 : IntermediateField L A) (x : T1) : tc (rfl : T1 = T1) x = x := rfl

end EqualIntermediateFieldCast
end G
end PadicSections
