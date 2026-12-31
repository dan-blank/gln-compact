import Mathlib
import AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.PlaceRestriction

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotA3

open PadicSections.B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem val_pos {V : HPlace K F} {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  lt_of_le_of_ne zero_le (Voc_unif_ne_zero V ht).symm

theorem arith_neg (a b : ℤ) (r : ℕ) (hb : b < 0) (hr : a.natAbs + 1 ≤ r) : b * r < a := by
  have h1 : -a ≤ (a.natAbs : ℤ) := by omega
  have h2 : (a.natAbs : ℤ) + 1 ≤ r := by omega
  have h3 : (b + 1) * (r : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
  nlinarith

theorem arch_big (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv K F, IsDivOf K F f D) {V : HPlace K F}
    {t : F} (ht : IsUnif V t) {y z : F} (hy : y ≠ 0) (hz : 1 < V.1.valuation z) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → V.1.valuation y < V.1.valuation z ^ r := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  obtain ⟨Dy, hDy⟩ := hD y hy
  obtain ⟨Dz, hDz⟩ := hD z hz0
  have h0 := val_pos ht
  have hb : Dz V < 0 := by
    by_contra hb0
    rw [not_lt] at hb0
    have : V.1.valuation t ^ Dz V ≤ V.1.valuation t ^ (0 : ℤ) :=
      zpow_le_zpow_right_of_le_one₀ h0 ht.1.le hb0
    rw [zpow_zero, ← hDz V t ht] at this
    exact absurd hz (not_lt.2 this)
  refine ⟨(Dy V).natAbs + 1, fun r hr => ?_⟩
  rw [hDy V t ht, hDz V t ht, ← zpow_natCast, ← zpow_mul]
  exact zpow_lt_zpow_right_of_lt_one₀ h0 ht.1 (arith_neg _ _ r hb hr)

theorem eq_of_le (hU : ∀ V : HPlace K F, ∃ t : F, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv K F, IsDivOf K F f D) {V W : HPlace K F}
    (h : V.1 ≤ W.1) : V = W := by
  apply Subtype.ext
  apply le_antisymm h
  intro w hw
  by_contra hwV
  apply W.2.2
  rw [eq_top_iff]
  intro a _
  by_cases ha : a = 0
  · rw [ha]; exact W.1.zero_mem
  have hw0 : w ≠ 0 := fun h0 => hwV (h0 ▸ V.1.zero_mem)
  obtain ⟨t, ht⟩ := hU V
  have hw1 : 1 < V.1.valuation w := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hwV
  obtain ⟨R, hR⟩ := arch_big hD ht ha hw1
  have hpos : 0 < V.1.valuation w ^ R :=
    pow_pos (lt_of_le_of_ne zero_le (by rw [Ne, eq_comm, Valuation.zero_iff]; exact hw0)) R
  have h1 : a / w ^ R ∈ V.1 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow]
    exact (div_le_one₀ hpos).2 (hR R le_rfl).le
  have e : a = a / w ^ R * w ^ R := by
    rw [div_mul_cancel₀ a (pow_ne_zero R hw0)]
  rw [e]
  exact W.1.mul_mem _ _ (h h1) (W.1.pow_mem hw R)

end YFixQuotA3
end H
end PadicSections
