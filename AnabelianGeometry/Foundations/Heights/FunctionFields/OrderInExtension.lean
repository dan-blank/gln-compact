import Mathlib
import AnabelianGeometry.Foundations.Heights.FunctionFields.Defs
import AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders

namespace PadicSections
namespace G
namespace PlaceOrderUnderExtension

open B V Sa

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem order_at_place_eq_ord (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) {x : F} (hx : x ≠ 0)
    (V : HPlace k F) : placeOrder₅ k V x = PlaceOrder₂ V x := by
  classical
  have h : x ≠ 0 ∧ ∃ D, IsDivOf k F x D := ⟨hx, hD x hx⟩
  unfold placeOrder₅
  rw [dif_pos h]
  exact (placeOrder_eq_of_isDivOf hU h.2.choose_spec V).symm

end

end PlaceOrderUnderExtension
end G
end PadicSections
