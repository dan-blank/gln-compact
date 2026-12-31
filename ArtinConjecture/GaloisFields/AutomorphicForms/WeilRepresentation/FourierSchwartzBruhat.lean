import ArtinConjecture.GaloisFields.Statements.WeilRepresentation.Defs
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Topology Filter
open scoped Classical
namespace ArtinGaloisProofs.FourierSchwartzBruhat

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem no_small {z : ℂ} (hz : ∀ k : ℕ, ‖z ^ k - 1‖ ≤ 1 / 2) : z = 1 := by
  by_contra hne
  have h0 : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have key : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖z - 1‖ ≤ ‖z ^ (2 ^ k) - 1‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : z ^ (2 ^ (k + 1)) - 1 = (z ^ (2 ^ k) + 1) * (z ^ (2 ^ k) - 1) := by
        rw [pow_succ (2 : ℕ) k, pow_mul]; ring
      have h2 : (3 / 2 : ℝ) ≤ ‖z ^ (2 ^ k) + 1‖ := by
        have h := norm_sub_le (z ^ (2 ^ k) + 1) (z ^ (2 ^ k) - 1)
        have e2 : z ^ (2 ^ k) + 1 - (z ^ (2 ^ k) - 1) = 2 := by ring
        rw [e2] at h
        have := hz (2 ^ k)
        norm_num at h
        linarith
      rw [e, norm_mul, pow_succ]
      calc (3 / 2 : ℝ) ^ k * (3 / 2) * ‖z - 1‖ = (3 / 2) * ((3 / 2) ^ k * ‖z - 1‖) := by ring
        _ ≤ _ := mul_le_mul h2 ih (by positivity) (norm_nonneg _)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((1 / 2) / ‖z - 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  rw [div_lt_iff₀ h0] at hk
  linarith [key k, hz (2 ^ k)]

theorem ker_ball (ψ : AddChar F ℂ) (hc : Continuous ψ) : ∃ r : ℝ, 0 < r ∧ ∀ u : F, ‖u‖ < r → ψ u = 1 := by
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (0 : F))) (1 / 2) (by norm_num)
  refine ⟨r, hr, fun u hu => no_small fun k => ?_⟩
  rw [← AddChar.map_nsmul_eq_pow]
  have hk : ‖k • u‖ < r := lt_of_le_of_lt (IsUltrametricDist.norm_nsmul_le u k) hu
  have := h (x := k • u) (by simpa [dist_eq_norm] using hk)
  rw [dist_eq_norm, AddChar.map_zero_eq_one] at this
  exact this.le

variable [LocallyCompactSpace F]

variable [MeasurableSpace F] [BorelSpace F]

end ArtinGaloisProofs.FourierSchwartzBruhat
