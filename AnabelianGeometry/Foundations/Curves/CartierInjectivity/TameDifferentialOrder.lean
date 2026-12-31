import Mathlib
import AnabelianGeometry.Foundations.Curves.CartierInjectivity.LocalCoefficients

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V PadicSections.Z

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ord_eq_zero_of_valuation_eq_one (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) {V : HPlace k F} {x : F}
    (hx : x ≠ 0) (hv : V.1.valuation x = 1) : PlaceOrder₂ V x = 0 := by
  obtain ⟨t, ht⟩ := hU V
  have e := valuation_eq_zpow_placeOrder₂ hU hD hx V ht
  rw [hv, ← zpow_zero (V.1.valuation t)] at e
  exact (zpow_right_injective₀ (isUnif_valuation_pos₃ ht) (ne_of_lt ht.1) e).symm

end
end G
end PadicSections
