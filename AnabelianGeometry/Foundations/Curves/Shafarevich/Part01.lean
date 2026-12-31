import AnabelianGeometry.Foundations.Curves.Shafarevich.NoDefect
import AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

namespace PadicSections.G.ReductionWithoutDefect
open _root_.PadicSections.B _root_.PadicSections.V _root_.PadicSections.K IsLocalRing

theorem unif_ne {K F : Type} [Field K] [Field F] [Algebra K F] (P : HPlace K F) {t : F} (ht : IsUnif P t) :
    P.1.valuation t ≠ 0 := by
  intro h0
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ P.1 := by
    by_contra hc; push Not at hc; exact P.2.2 (eq_top_iff.2 fun a _ => hc a)
  have h1 : 1 < P.1.valuation a := not_le.1 fun hle => ha ((P.1.valuation_le_one_iff a).1 hle)
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (zero_mem _)
  have h2 : P.1.valuation a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := ht.2 a⁻¹ h2
  rw [h0] at h3
  have : P.1.valuation a⁻¹ = 0 := le_antisymm h3 zero_le
  exact inv_ne_zero ha0 ((Valuation.zero_iff _).1 this)

theorem inL_of_isDivOf₂ {K F : Type} [Field K] [Field F] [Algebra K F] {f : F} {R D : HDiv K F}
    (hR : IsDivOf K F f R) (h : ∀ P, -(D P) ≤ R P) : InL D f := by
  intro P t ht
  rw [hR P t ht]
  exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (unif_ne P ht)) ht.1.le (h P)

theorem neg_le_of_inL_of_isDivOf {K F : Type} [Field K] [Field F] [Algebra K F] (hU : ∀ P : HPlace K F, ∃ t, IsUnif P t)
    {f : F} {R D : HDiv K F} (hR : IsDivOf K F f R) (h : InL D f) : ∀ P, -(D P) ≤ R P := by
  intro P
  obtain ⟨t, ht⟩ := hU P
  have := h P t ht
  rw [hR P t ht] at this
  exact (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (unif_ne P ht)) ht.1).1 this

variable {E L Fb : Type} [Field E] [Field L] [Algebra E L] {u : ValuationSubring E} [Field Fb]
  [Algebra (ResidueField u) Fb]

end PadicSections.G.ReductionWithoutDefect
