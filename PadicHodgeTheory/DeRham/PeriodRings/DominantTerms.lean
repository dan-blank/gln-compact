import PadicHodgeTheory.DeRham.RobbaRings.Action
import PadicHodgeTheory.DeRham.LocallyAnalytic.PadicLogarithm

noncomputable section

namespace DeRhamLocal.PeriodAux

open WittVector Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹
local notation "⟪" x "⟫" => ainfToRobbaField p (teichmuller p x)

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem p_pos : (0 : ℝ) < p := one_pos.trans one_lt_p
theorem q_pos : (0 : ℝ) < 𝐪 := inv_pos.2 p_pos
theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ one_lt_p
theorem rad_pos : 0 < rad p := q_pos.trans inv_lt_rad
theorem q_rad_lt_one : 𝐪 ^ rad p < 1 := Real.rpow_lt_one q_pos.le q_lt_one rad_pos
theorem p_ne_zero : (p : ExtendedRobbaField p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

section
variable {K : Type*} [NormedField K]

def Sim (a b : K) : Prop := ‖a - b‖ < ‖b‖

theorem Sim.ne_zero {a b : K} (h : Sim a b) : b ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)

theorem Sim.refl {a : K} (h : a ≠ 0) : Sim a a := by simpa [Sim] using h

theorem Sim.mul_left {a b c : K} (h : Sim a b) (hc : c ≠ 0) : Sim (c * a) (c * b) := by
  unfold Sim at *
  rw [← mul_sub, norm_mul, norm_mul]
  exact mul_lt_mul_of_pos_left h (norm_pos_iff.2 hc)

variable [IsUltrametricDist K]

theorem Sim.norm_eq {a b : K} (h : Sim a b) : ‖a‖ = ‖b‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - b) (y := b) (ne_of_lt h)
  rwa [sub_add_cancel, max_eq_right (le_of_lt h)] at this

theorem Sim.symm {a b : K} (h : Sim a b) : Sim b a := by
  unfold Sim
  rw [norm_sub_rev, h.norm_eq]; exact h

theorem Sim.trans {a b c : K} (h : Sim a b) (h' : Sim b c) : Sim a c := by
  have := IsUltrametricDist.norm_add_le_max (a - b) (b - c)
  rw [sub_add_sub_cancel] at this
  exact this.trans_lt (max_lt (h'.norm_eq ▸ h) h')

end

theorem frobenius_teich (x : Flat p) : WittVector.frobenius (teichmuller p x) = teichmuller p (x ^ p) := by
  rw [frobenius_eq_map_frobenius, map_teichmuller, frobenius_def]

theorem res_T (x : Flat p) : res p (ainfToRobbaInterval p (teichmuller p x)) = ⟪x⟫ := rfl
theorem frob_T (x : Flat p) : frob p (ainfToRobbaInterval p (teichmuller p x)) = ⟪x ^ p⟫ := by rw [frob_toInterval, frobenius_teich]

theorem norm_res_le (b : ExtendedRobbaInterval p) : ‖res p b‖ ≤ ‖b‖ := by rw [norm_robbaInterval_eq_max]; exact le_max_left _ _
theorem norm_frob_le (b : ExtendedRobbaInterval p) : ‖frob p b‖ ≤ ‖b‖ := by rw [norm_robbaInterval_eq_max]; exact le_max_right _ _

theorem T_ne_zero {x : Flat p} (h : x ≠ 0) : ⟪x⟫ ≠ 0 :=
  ((isUnit_toInterval_teichmuller h).map (res p)).ne_zero

theorem ne_zero_of_T {x : Flat p} (h : ⟪x⟫ ≠ 0) : x ≠ 0 := by
  rintro rfl
  simp at h

theorem pFlat_ne_zero₄ : pF p ≠ 0 := by
  intro h
  have := tiltNorm_pFlat (p := p)
  rw [nrm_eq_zero.2 h] at this
  exact q_pos.ne this

theorem exists_dom {b : ExtendedRobbaInterval p} (h₁ : res p b ≠ 0) (h₂ : frob p b ≠ 0) : ∃ (k n n' : ℕ) (x x' : Flat p),
    (n = n' → x = x') ∧ Sim ((p * ⟪pF p⟫) ^ k * res p b) (p ^ n * ⟪x⟫) ∧
      Sim ((p * ⟪pF p ^ p⟫) ^ k * frob p b) (p ^ n' * ⟪x' ^ p⟫) := by
  have n₁ := norm_pos_iff.2 h₁
  have n₂ := norm_pos_iff.2 h₂
  obtain ⟨a, k, b', e, le⟩ := exists_fraction_norm_sub_le_robbaInterval b (η := min ‖res p b‖ ‖frob p b‖ / 2) (by positivity)
  have m₁ := min_le_left ‖res p b‖ ‖frob p b‖
  have m₂ := min_le_right ‖res p b‖ ‖frob p b‖
  have s₁ : Sim (res p b') (res p b) := by
    unfold Sim
    rw [norm_sub_rev, ← map_sub]
    linarith [norm_res_le (b - b')]
  have s₂ : Sim (frob p b') (frob p b) := by
    unfold Sim
    rw [norm_sub_rev, ← map_sub]
    linarith [norm_frob_le (b - b')]
  have e₁ : (p * ⟪pF p⟫) ^ k * res p b' = ainfToRobbaField p a := by
    have := congrArg (res p) e
    rw [map_mul, map_pow, map_mul, map_mul, map_natCast, map_natCast, res_T] at this
    exact this
  have e₂ : (p * ⟪pF p ^ p⟫) ^ k * frob p b' = ainfToRobbaField p (WittVector.frobenius a) := by
    have := congrArg (frob p) e
    rw [map_mul, map_pow, map_mul, map_mul, map_natCast, map_natCast, frob_T] at this
    exact this
  have t₁ := s₁.symm.mul_left (pow_ne_zero k (mul_ne_zero p_ne_zero (T_ne_zero pFlat_ne_zero₄)))
  have t₂ := s₂.symm.mul_left (pow_ne_zero k (mul_ne_zero p_ne_zero (T_ne_zero (pow_ne_zero p pFlat_ne_zero₄))))
  rw [e₁] at t₁
  rw [e₂] at t₂
  obtain ⟨n, hn⟩ := exists_dominant (a := a) (fun h => t₁.ne_zero (by rw [h, map_zero]))
  obtain ⟨n', hn'⟩ := exists_dominant (a := WittVector.frobenius a) (fun h => t₂.ne_zero (by rw [h, map_zero]))
  rw [coeff_frobenius_charP, map_pow (rt n')] at hn'
  rw [norm_sub_rev] at hn hn'
  exact ⟨k, n, n', rt n (a.coeff n), rt n' (a.coeff n'), fun h => by rw [h], t₁.trans (Sim.symm hn),
    t₂.trans (Sim.symm hn')⟩

theorem exists_dom_eq {b : ExtendedRobbaInterval p} (h₁ : res p b ≠ 0) (h₂ : frob p b ≠ 0) {y : Flat p}
    (h : ‖frob p b‖ = ‖⟪y⟫‖ * ‖res p b‖) : ∃ (k n : ℕ) (x : Flat p),
    Sim ((p * ⟪pF p⟫) ^ k * res p b) (p ^ n * ⟪x⟫) ∧
      Sim ((p * ⟪pF p ^ p⟫) ^ k * frob p b) (p ^ n * ⟪x ^ p⟫) ∧
        nrm (x ^ p * pF p ^ k) = nrm (x * (pF p ^ p) ^ k * y) := by
  obtain ⟨k, n, n', x, x', hx, s₁, s₂⟩ := exists_dom h₁ h₂
  have key : ‖(p : ExtendedRobbaField p) ^ (n' : ℤ) * ⟪x' ^ p * pF p ^ k⟫‖ = ‖(p : ExtendedRobbaField p) ^ (n : ℤ) * ⟪x * (pF p ^ p) ^ k * y⟫‖ := by
    have e₁ := s₁.norm_eq
    have e₂ := s₂.norm_eq
    rw [zpow_natCast, zpow_natCast, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, norm_mul, norm_mul (_ * _), norm_mul (_ * _), ← e₁, ← e₂,
      map_pow _ _ k, map_pow _ _ k, map_pow _ _ k, map_pow _ _ k]
    simp only [norm_mul, norm_pow, h, mul_pow]
    ring
  have := exponent_eq (mul_ne_zero (ne_zero_of_T (right_ne_zero_of_mul s₂.ne_zero))
    (pow_ne_zero k pFlat_ne_zero₄)) key
  obtain ⟨e, hn⟩ := this
  obtain rfl : n = n' := by exact_mod_cast e.symm
  obtain rfl := hx rfl
  exact ⟨k, n, x, s₁, s₂, hn⟩

theorem isUnit_of_norm {b : ExtendedRobbaInterval p} (h₁ : res p b ≠ 0) (h₂ : frob p b ≠ 0) {y : Flat p}
    (h : ‖frob p b‖ = ‖⟪y⟫‖ * ‖res p b‖) : IsUnit b := by
  obtain ⟨k, n, x, s₁, s₂, -⟩ := exists_dom_eq h₁ h₂ h
  have hp : IsUnit (p : ExtendedRobbaInterval p) := by
    have : IsUnit (p : ℚ_[p]) := IsUnit.mk0 _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    simpa using this.map (algebraMap ℚ_[p] (ExtendedRobbaInterval p))
  have hu : IsUnit ((p : ExtendedRobbaInterval p) ^ n * ainfToRobbaInterval p (teichmuller p x)) :=
    (hp.pow n).mul (isUnit_toInterval_teichmuller (ne_zero_of_T (right_ne_zero_of_mul s₁.ne_zero)))
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨c, -, hc⟩ := exists_inv_mem (S := ⊤) (by simp) (b := ((p : ExtendedRobbaInterval p) * ainfToRobbaInterval p (teichmuller p (pF p))) ^ k * b) hv
    trivial trivial
    (by simp only [map_sub, map_mul, map_pow (res p), map_natCast, res_T]; exact s₁)
    (by simp only [map_sub, map_mul, map_pow (frob p), map_natCast, frob_T]; exact s₂)
  exact IsUnit.of_mul_eq_one (((p : ExtendedRobbaInterval p) * ainfToRobbaInterval p (teichmuller p (pF p))) ^ k * c) (by rw [← hc]; ring)

theorem exists_norm_toInterval_teichmuller_sub_le {η : ℝ} (pos : 0 < η) : ∃ δ > 0, ∀ x y : Flat p, nrm (x - y) ≤ δ →
    ‖ainfToRobbaInterval p (teichmuller p x) - ainfToRobbaInterval p (teichmuller p y)‖ ≤ η := by
  obtain ⟨δ, hδ, h⟩ := exists_teichmuller_near (p := p) pos
  refine ⟨δ, hδ, fun x y le => ?_⟩
  rw [norm_robbaInterval_eq_max, map_sub, map_sub, res_T, res_T, frob_T, frob_T]
  refine max_le (h _ _ le) (h _ _ ?_)
  rw [← sub_pow_char, nrm_pow]
  exact (pow_le_of_le_one (nrm_nonneg _) (nrm_le_one _) (Fact.out : p.Prime).ne_zero).trans le

theorem nrm_pow_sub_one_le (x : Flat p) (n : ℕ) : nrm (x ^ n - 1) ≤ nrm (x - 1) :=
  flat_dvd_iff.1 (sub_one_dvd_pow_sub_one x n)

theorem root_zero₃ (x : Flat p) : rt 0 x = x := by simpa using root_pow₂ 0 x

end DeRhamLocal.PeriodAux
