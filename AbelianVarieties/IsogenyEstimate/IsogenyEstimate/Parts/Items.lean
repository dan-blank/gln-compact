import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LatticeSizes
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.Items₂

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.A Complex

section Tau

variable (L : PeriodPair)

lemma red_ne (hL : Reduced L) : L.ω₁ ≠ 0 ∧ L.ω₂ ≠ 0 := by
  obtain ⟨h1, -, h3⟩ := hL
  exact ⟨fun h => by simp [h] at h1, fun h => by rw [h, zero_div, norm_zero] at h3; linarith⟩

end Tau

end IsogenyEstimate.TranscendenceArgument.Items₂

namespace IsogenyEstimate.TranscendenceArgument.Items₂

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.A Filter Topology

section Phi

variable {l : ℂ} (Λ : Lat l) (ℓ : ℕ)

lemma ev_le (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4) :
    ‖ev Λ ℓ i / Λ.varpi i‖ ≤ 1 := by
  obtain ⟨a1, a2⟩ := red_ne _ Λ.red1
  obtain ⟨b1, b2⟩ := red_ne _ Λ.red2
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := Λ.red1.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have m2 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := Λ.red2.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr b1), one_mul] at this; exact this
  have m3 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L1.ω₁‖ :=
    (IsogenyEstimate.TranscendenceArgument.A2a_holds Λ.L2 Λ.red2).2 _ (PeriodPair.mem_lattice.mpr ⟨Λ.M 0 0, Λ.M 0 1, Λ.hM0.symm⟩) a1
  set D := 2 * (Λ.N : ℝ) * ℓ with hD
  have hη : eta Λ ℓ = ‖Λ.L2.ω₁‖ / D := rfl
  by_cases hD0 : D = 0
  · have : ev Λ ℓ i = 0 := by simp [ev, hη, hD0]
    simp [this]
  have hDp : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hD0)
  have hN1 : 1 ≤ (Λ.N : ℝ) := by
    rcases Nat.eq_zero_or_pos Λ.N with h | h
    · exact absurd (by rw [hD, h]; simp) hD0
    · exact_mod_cast h
  have hD1 : 1 ≤ D := by rw [hD]; nlinarith
  have key : ∀ (x p : ℝ), 0 < p → ‖Λ.L2.ω₁‖ * x ≤ D * p → |eta Λ ℓ| * x / p ≤ 1 := by
    intro x p hp h
    rw [hη, abs_of_nonneg (by positivity), div_le_one hp, div_mul_eq_mul_div, div_le_iff₀ hDp]
    linarith
  have hM00 := hM 0 1
  have hM11 := hM 1 1
  fin_cases i <;> simp only [ev, Lat.varpi, Lat.w2, Lat.Mw] <;> norm_num
  · refine key _ _ (norm_pos_iff.mpr a1) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 0 1 : ℝ)]
  · refine key _ _ (norm_pos_iff.mpr a2) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 1 1 : ℝ)]
  · have hp : 0 < ‖Λ.L2.ω₂‖ := norm_pos_iff.mpr b2
    rw [hη, abs_of_nonneg (by positivity), div_div, div_le_one (by positivity)]
    nlinarith

end Phi

end IsogenyEstimate.TranscendenceArgument.Items₂
