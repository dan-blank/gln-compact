import AnabelianGeometry.Foundations.Heights.FunctionFields.Defs

namespace PadicSections
namespace G
namespace Sa

open B Classical

noncomputable section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def ChosenPrincipalDivisor (f : F) : HDiv k F := if h : f ≠ 0 ∧ ∃ D, IsDivOf k F f D then h.2.choose else 0

theorem placeOrder_eq_chosenPrincipalDivisor (V : HPlace k F) (f : F) : placeOrder₅ k V f = (ChosenPrincipalDivisor (k := k) f) V := by
  unfold placeOrder₅ ChosenPrincipalDivisor; split_ifs <;> simp

theorem isDivOf_chosenPrincipalDivisor (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) {f : F} (hf : f ≠ 0) :
    IsDivOf k F f (ChosenPrincipalDivisor (k := k) f) := by
  have h : f ≠ 0 ∧ ∃ D, IsDivOf k F f D := ⟨hf, hd f hf⟩
  unfold ChosenPrincipalDivisor; rw [dif_pos h]; exact h.2.choose_spec

theorem valuation_uniformizer_pos₃ {V : HPlace k F} {t : F} (htu : IsUnif V t) : 0 < V.1.valuation t :=
  lt_of_le_of_ne zero_le (Ne.symm (Voc_unif_ne_zero V htu))

theorem valuation_le_iff_placeOrder_le (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) (V : HPlace k F) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : V.1.valuation a ≤ V.1.valuation b ↔ placeOrder₅ k V b ≤ placeOrder₅ k V a := by
  obtain ⟨t, htu⟩ := hu V
  rw [placeOrder_eq_chosenPrincipalDivisor, placeOrder_eq_chosenPrincipalDivisor, isDivOf_chosenPrincipalDivisor hd ha V t htu, isDivOf_chosenPrincipalDivisor hd hb V t htu]
  exact zpow_le_zpow_iff_right_of_lt_one₀ (valuation_uniformizer_pos₃ htu) htu.1

end

end Sa
end G
end PadicSections
