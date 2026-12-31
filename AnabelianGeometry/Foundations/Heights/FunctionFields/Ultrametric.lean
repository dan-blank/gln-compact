import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.DivisorFiniteness.EffectiveDivisorsAndClasses
import AnabelianGeometry.Foundations.Heights.FunctionFields.Divisor

namespace PadicSections
namespace G
namespace Sa

open B Classical

noncomputable section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem placeOrder_one (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) (V : HPlace k F) : placeOrder₅ k V (1 : F) = 0 := by
  obtain ⟨t, htu⟩ := hu V
  have e := isDivOf_chosenPrincipalDivisor hd (one_ne_zero (α := F)) V t htu
  rw [map_one] at e
  rw [placeOrder_eq_chosenPrincipalDivisor]
  have e2 : V.1.valuation t ^ (0 : ℤ) = V.1.valuation t ^ (ChosenPrincipalDivisor (k := k) (1 : F) V) := by
    rw [zpow_zero]; exact e
  exact ((zpow_right_strictAnti₀ (valuation_uniformizer_pos₃ htu) htu.1).injective e2).symm

theorem valuation_lt_one_iff_placeOrder_pos (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) (V : HPlace k F) {a : F} (ha : a ≠ 0) :
    V.1.valuation a < 1 ↔ 0 < placeOrder₅ k V a := by
  have h := valuation_le_iff_placeOrder_le hu hd V one_ne_zero ha
  rw [map_one, placeOrder_one hu hd V] at h
  rw [← not_le, h, not_le]

end

end Sa
end G
end PadicSections
