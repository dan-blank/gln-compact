import Mathlib
import AnabelianGeometry.Foundations.LocalFields.NormOneUnits.Binomial
namespace PadicSections.G.PadicUnitGroups
theorem norm_sub_le_max_padicComplex₃ {l : ℕ} [Fact l.Prime] (a b : ℂ_[l]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _
theorem norm_sub_one_lt_of_norm_pow_sub_one_lt {l : ℕ} [hl : Fact l.Prime] (u : ℂ_[l]) (hu : ‖u‖ ≤ 1)
    (h : ‖u ^ l - 1‖ < 1) : ‖u - 1‖ < 1 := by
  have hx1 : ‖u - 1‖ ≤ 1 := by
    refine (norm_sub_le_max_padicComplex₃ _ _).trans (max_le hu (by simp))
  have hb := norm_add_one_pow_sub_one_sub_pow_le₂ (u - 1) hx1
  rw [sub_add_cancel] at hb
  have e : (u - 1) ^ l = (u ^ l - 1) - (u ^ l - 1 - (u - 1) ^ l) := by ring
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  have h2 : ‖(u - 1) ^ l‖ < 1 := by
    rw [e]
    refine (norm_sub_le_max_padicComplex₃ _ _).trans_lt (max_lt h ?_)
    calc _ ≤ (l : ℝ)⁻¹ * ‖u - 1‖ := hb
      _ ≤ (l : ℝ)⁻¹ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hl1
  rw [norm_pow] at h2
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hl.out.ne_zero).mp h2
end PadicSections.G.PadicUnitGroups
