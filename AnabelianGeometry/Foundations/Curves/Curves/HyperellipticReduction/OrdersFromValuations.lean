import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.ValuationBasic
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.CoordinatesOfPlace

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem uniformizer_valuation_pos (V : PadicSections.B.HPlace K F) {t : F} (ht : PadicSections.B.IsUnif V t) :
    0 < V.1.valuation t := by
  rw [zero_lt_iff, ne_eq, Valuation.zero_iff]; exact ne_zero_of_isUnif₁₃ V ht

theorem le_divisor_apply_of_valuation_le_zpow {V : PadicSections.B.HPlace K F} {t h : F} {E : PadicSections.B.HDiv K F} (hE : PadicSections.B.IsDivOf K F h E)
    (ht : PadicSections.B.IsUnif V t) {m : ℤ} (hm : V.1.valuation h ≤ V.1.valuation t ^ m) : m ≤ E V := by
  rw [hE V t ht] at hm
  exact (zpow_le_zpow_iff_right_of_lt_one₀ (uniformizer_valuation_pos V ht) ht.1).1 hm

theorem valuation_le_zpow_of_le_divisor_apply {V : PadicSections.B.HPlace K F} {t h : F} {E : PadicSections.B.HDiv K F} (hE : PadicSections.B.IsDivOf K F h E)
    (ht : PadicSections.B.IsUnif V t) {m : ℤ} (hm : m ≤ E V) : V.1.valuation h ≤ V.1.valuation t ^ m := by
  rw [hE V t ht]
  exact (zpow_le_zpow_iff_right_of_lt_one₀ (uniformizer_valuation_pos V ht) ht.1).2 hm

theorem divisor_const_eq_zero {c : K} (hc : c ≠ 0) {E : PadicSections.B.HDiv K F}
    (hE : PadicSections.B.IsDivOf K F (algebraMap K F c) E) (hU : ∀ V : PadicSections.B.HPlace K F, ∃ t, PadicSections.B.IsUnif V t) :
    E = 0 := by
  ext V
  obtain ⟨t, ht⟩ := hU V
  have h1 : 0 ≤ E V := le_divisor_apply_of_valuation_le_zpow hE ht (by rw [zpow_zero]; exact PlaceChartPoint.cle V c)
  have h2 : V.1.valuation (algebraMap K F c) = 1 := PlaceChartPoint.cval V c hc
  have h3 : E V ≤ 0 := by
    by_contra hh
    push Not at hh
    have := valuation_le_zpow_of_le_divisor_apply hE ht (m := 1) (by omega)
    rw [h2, zpow_one] at this
    exact absurd (this.trans_lt ht.1) (lt_irrefl _)
  rw [Finsupp.coe_zero, Pi.zero_apply]; omega

end K
end PadicSections

end
