import Mathlib

open Polynomial

namespace AbsoluteGrothendieck

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem exists_norm_btwn_of_isAlgClosed [IsAlgClosed K] {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ x : K, a < ‖x‖ ∧ ‖x‖ < b := by
  rcases ha.eq_or_lt with rfl | ha
  · exact NormedField.exists_norm_lt K hab
  · have hba : 1 < b / a := (one_lt_div ha).2 hab
    obtain ⟨x1, hx1⟩ := NormedField.exists_one_lt_norm K
    obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt ‖x1‖ hba
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · simp at hq; linarith
      · exact h
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq x1 hq0
    have hwq : ‖w‖ ^ q = ‖x1‖ := by rw [← norm_pow, hw]
    have hw1 : 1 < ‖w‖ := by
      by_contra h
      push Not at h
      have : ‖w‖ ^ q ≤ 1 := pow_le_one₀ (norm_nonneg _) h
      linarith
    have hw2 : ‖w‖ < b / a := by
      by_contra h
      push Not at h
      have : (b / a) ^ q ≤ ‖w‖ ^ q := pow_le_pow_left₀ (by positivity) h q
      linarith
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow ha hw1
    refine ⟨w ^ (n + 1), ?_, ?_⟩
    · rw [norm_zpow]; exact hn2
    · have hw0 : ‖w‖ ≠ 0 := by positivity
      rw [norm_zpow, zpow_add_one₀ hw0]
      calc ‖w‖ ^ n * ‖w‖ ≤ a * ‖w‖ := by gcongr
        _ < a * (b / a) := by gcongr
        _ = b := by field_simp

end AbsoluteGrothendieck
