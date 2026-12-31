import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.LimitInequalityStatements
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.Torsion

open Filter Topology
noncomputable section
namespace HeightLimitLattices
open AbcFoundations MumfordTateTateForms
namespace Scales

theorem pow_between {l : ℕ} (hl : 2 ≤ l) {y : ℝ} (hy : 0 ≤ y) :
    ∃ c : ℕ, 1 ≤ c ∧ y ≤ c * Real.log l ∧ c * Real.log l ≤ y + Real.log l := by
  have h : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl)
  refine ⟨⌊y / Real.log l⌋₊ + 1, by omega, ?_, ?_⟩
  · have := Nat.lt_floor_add_one (y / Real.log l)
    rw [div_lt_iff₀ h] at this
    push_cast; exact this.le
  · have := Nat.floor_le (div_nonneg hy h.le)
    rw [le_div_iff₀ h] at this
    push_cast; linarith

theorem ev_log (K s e : ℝ) (he : 0 < e) : ∀ᶠ t : ℝ in atTop, K + s * Real.log (2 * t) ≤ e * t := by
  have h1 := (Real.isLittleO_log_id_atTop.const_mul_left s).def (half_pos he)
  filter_upwards [h1, eventually_ge_atTop ((K + s * Real.log 2) / (e / 2)), eventually_gt_atTop 0] with t a b c
  rw [Real.log_mul two_ne_zero c.ne']
  rw [div_le_iff₀ (half_pos he)] at b
  have := le_abs_self (s * Real.log t)
  simp only [Real.norm_eq_abs, id, abs_of_pos c] at a
  nlinarith

theorem le_of_log {x y : ℕ} (hy : 0 < y) (h : Real.log x ≤ Real.log y) : x ≤ y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · omega
  have := (Real.log_le_log_iff (by exact_mod_cast hx) (by exact_mod_cast hy)).1 h
  exact_mod_cast this

theorem log_rho {n ρ R lam : ℕ} {C' T : ℝ} (hC : 0 < C') (hT : 1 ≤ T) (hl : 1 ≤ lam)
    (hR : (R : ℝ) ≤ C' * ((lam : ℝ) ^ ρ * T ^ 5 + T ^ 3)) :
    Real.log ((2 * (2 * R + 1) ^ (n + 1) : ℕ) : ℝ) ≤
      Real.log 2 + (n + 1) * (Real.log (4 * C' + 1) + ρ * Real.log lam + 5 * Real.log T) := by
  have hl' : (1 : ℝ) ≤ lam := by exact_mod_cast hl
  have h1 : (1 : ℝ) ≤ (lam : ℝ) ^ ρ := one_le_pow₀ hl'
  have h2 : T ^ 3 ≤ T ^ 5 := pow_le_pow_right₀ hT (by norm_num)
  have h3 : 1 ≤ T ^ 3 := one_le_pow₀ hT
  have h4 : T ^ 5 ≤ (lam : ℝ) ^ ρ * T ^ 5 := le_mul_of_one_le_left (by positivity) h1
  have h5 : (2 * R + 1 : ℝ) ≤ (4 * C' + 1) * ((lam : ℝ) ^ ρ * T ^ 5) := by
    have := mul_le_mul_of_nonneg_left (h2.trans h4) hC.le
    nlinarith
  have h6 := Real.log_le_log (by positivity) h5
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at h6
  push_cast at h6 ⊢
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
  push_cast
  have : (0 : ℝ) ≤ n + 1 := by positivity
  have := mul_le_mul_of_nonneg_left h6 this
  linarith

end Scales
open Scales

end HeightLimitLattices
