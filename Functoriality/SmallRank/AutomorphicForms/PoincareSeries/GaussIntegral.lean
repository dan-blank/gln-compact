import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Telescoping
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}

theorem no_small {z : ℂ} (hz : ‖z‖ = 1) (h : ∀ k : ℕ, ‖z ^ k - 1‖ < 1) : z = 1 := by
  have key : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖z - 1‖ ≤ ‖z ^ (2 ^ k) - 1‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := h (2 ^ k)
      have h2 : ‖z ^ (2 ^ k)‖ = 1 := by rw [norm_pow, hz, one_pow]
      rw [pow_succ 2 k, pow_mul]
      generalize z ^ (2 ^ k) = u at h1 h2 ih
      have h3 := parallelogram_law_with_norm ℂ u 1
      rw [h2, norm_one] at h3
      have h4 : 3 / 2 ≤ ‖u + 1‖ := by
        have := norm_nonneg (u + 1); have := norm_nonneg (u - 1); nlinarith
      rw [show u ^ 2 - 1 = (u + 1) * (u - 1) by ring, norm_mul, pow_succ]
      have := norm_nonneg (u - 1)
      nlinarith
  by_contra hne
  have hp : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖z - 1‖⁻¹) (show (1 : ℝ) < 3 / 2 by norm_num)
  have := (key k).trans_lt (h _)
  rw [inv_lt_iff_one_lt_mul₀ hp] at hk
  linarith

end AdelicSymplecticBasics
