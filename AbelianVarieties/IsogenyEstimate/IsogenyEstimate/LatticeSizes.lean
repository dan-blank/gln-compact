import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

open IsogenyEstimate.TranscendenceArgument

lemma omega_one_ne_zero (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0
  simpa using this

lemma normSq_lower (m n : ℝ) (τ : ℂ) (h1 : |τ.re| ≤ 1 / 2) (h2 : 1 ≤ ‖τ‖) :
    m ^ 2 - |m| * |n| + n ^ 2 ≤ ‖(m : ℂ) + n * τ‖ ^ 2 := by
  have hτ : 1 ≤ τ.re ^ 2 + τ.im ^ 2 := by
    have h := Complex.sq_norm τ
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg τ]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, zero_mul, sub_zero, zero_add]
  have hmn : |m * n * τ.re| ≤ |m| * |n| / 2 := by
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg m, abs_nonneg n, mul_nonneg (abs_nonneg m) (abs_nonneg n)]
  have h3 := mul_le_mul_of_nonneg_left hτ (sq_nonneg n)
  nlinarith [abs_le.mp hmn]

lemma three_quarter (a b : ℝ) :
    3 / 4 * (max a b) ^ 2 ≤ a ^ 2 - a * b + b ^ 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg (a - b / 2)]
  · rw [max_eq_left h]; nlinarith [sq_nonneg (b - a / 2)]

lemma lin_eq (L : PeriodPair) (m n : ℂ) :
    m * L.ω₁ + n * L.ω₂ = L.ω₁ * (m + n * (L.ω₂ / L.ω₁)) := by
  have := omega_one_ne_zero L
  field_simp

lemma lower_tau (m n : ℝ) (τ : ℂ) (h1 : |τ.re| ≤ 1 / 2) (h2 : 1 ≤ ‖τ‖) :
    Real.sqrt 3 / 2 * max |m| |n| ≤ ‖(m : ℂ) + n * τ‖ := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hq := three_quarter |m| |n|
  have hl := normSq_lower m n τ h1 h2
  rw [sq_abs, sq_abs] at hq
  have hsq : (Real.sqrt 3 / 2 * max |m| |n|) ^ 2 ≤ ‖(m : ℂ) + n * τ‖ ^ 2 := by
    rw [mul_pow, div_pow, hs]; linarith
  have h0 : 0 ≤ Real.sqrt 3 / 2 * max |m| |n| :=
    mul_nonneg (by positivity) (le_max_of_le_left (abs_nonneg m))
  exact (pow_le_pow_iff_left₀ h0 (norm_nonneg _) two_ne_zero).mp hsq

lemma int_form_pos (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) : 1 ≤ m ^ 2 - |m| * |n| + n ^ 2 := by
  have hm := sq_abs m
  have hn := sq_abs n
  rcases h with h | h
  · have := abs_pos.mpr h
    nlinarith [sq_nonneg (|m| - 2 * |n|), abs_nonneg n]
  · have := abs_pos.mpr h
    nlinarith [sq_nonneg (|n| - 2 * |m|), abs_nonneg m]

end IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.PeriodLatticeBounds

theorem A2a_holds : IsogenyEstimate.TranscendenceArgument.A.ReducedBasisShortestVector := by
  intro L hL
  obtain ⟨_, h1, h2⟩ := hL
  have hω := omega_one_ne_zero L
  refine ⟨fun m n => ?_, fun w hw hw0 => ?_⟩
  · have e : ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) =
        L.ω₁ * (((m : ℝ) : ℂ) + ((n : ℝ) : ℂ) * (L.ω₂ / L.ω₁)) := by
      rw [lin_eq]; push_cast; ring
    rw [e, norm_mul]
    have := lower_tau (m : ℝ) (n : ℝ) _ h1 h2
    nlinarith [norm_nonneg L.ω₁]
  · obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    have hmn : m ≠ 0 ∨ n ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hw0
      simp [hc.1, hc.2]
    have hk := int_form_pos m n hmn
    have hk' : (1 : ℝ) ≤ (m : ℝ) ^ 2 - |(m : ℝ)| * |(n : ℝ)| + (n : ℝ) ^ 2 := by
      exact_mod_cast hk
    have e : ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) =
        L.ω₁ * (((m : ℝ) : ℂ) + ((n : ℝ) : ℂ) * (L.ω₂ / L.ω₁)) := by
      rw [lin_eq]; push_cast; ring
    rw [e, norm_mul]
    have hl := normSq_lower (m : ℝ) (n : ℝ) _ h1 h2
    have hx : 1 ≤ ‖((m : ℝ) : ℂ) + ((n : ℝ) : ℂ) * (L.ω₂ / L.ω₁)‖ := by
      have h1' : (1 : ℝ) ^ 2 ≤ ‖((m : ℝ) : ℂ) + ((n : ℝ) : ℂ) * (L.ω₂ / L.ω₁)‖ ^ 2 := by
        linarith
      exact (pow_le_pow_iff_left₀ zero_le_one (norm_nonneg _) two_ne_zero).mp h1'
    nlinarith [norm_nonneg L.ω₁]

end IsogenyEstimate.TranscendenceArgument
