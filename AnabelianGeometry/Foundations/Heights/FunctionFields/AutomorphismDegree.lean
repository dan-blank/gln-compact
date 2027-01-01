import Mathlib
import AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.FunctionField
import AnabelianGeometry.Foundations.Heights.FunctionFields.Defs
import AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G
namespace AdjoinRelativeDegree

open B Sa

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem fun_le [IsAlgClosed k] {A B : IntermediateField k L} (hA : IsFunField k A) (h : A ≤ B)
    (hr : A.relfinrank B ≠ 0) : IsFunField k B := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le h] at hr
  have : FiniteDimensional A (IntermediateField.extendScalars h) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hr)
  have h1 : IsFunField k (IntermediateField.extendScalars h) := isFunField_of_finiteDimensional₅ hA
  let e : (IntermediateField.extendScalars h) ≃ₐ[k] B :=
    { RingEquiv.refl _ with commutes' := fun _ => rfl }
  exact isFunField_of_algEquiv e h1

end

end AdjoinRelativeDegree
end G
end PadicSections
