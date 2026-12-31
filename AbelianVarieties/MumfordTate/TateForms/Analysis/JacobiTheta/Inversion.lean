import AbelianVarieties.MumfordTate.TateForms.Analysis.JacobiTheta.HeatEquation

open Complex
open scoped Real
noncomputable section
namespace MumfordTateTateForms.LG
variable {a u v τ : ℂ} {k : ℕ}

theorem thetaTerm_eq_cexp_mul_jacobiTheta_term (b x t : ℂ) (n : ℤ) :
    jt b x t n = cexp (2 * π * I * b * x + π * I * b ^ 2 * t) * jacobiTheta₂_term n (x + b * t) t := by
  rw [jt, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

theorem summable_norm_thetaTerm₂ {b x t : ℂ} (ht : 0 < t.im) : Summable fun n : ℤ => ‖jt b x t n‖ := by
  refine summable_norm_iff.mpr ?_
  exact (((summable_jacobiTheta₂_term_iff _ _).mpr ht).mul_left
    (cexp (2 * π * I * b * x + π * I * b ^ 2 * t))).congr fun n => (thetaTerm_eq_cexp_mul_jacobiTheta_term b x t n).symm

def IntPairSumEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun s := Sum.elim (fun p => (p.1 + p.2, p.1 - p.2)) (fun p => (p.1 + p.2 + 1, p.1 - p.2)) s
  invFun x := if (x.1 + x.2) % 2 = 0 then Sum.inl ((x.1 + x.2) / 2, (x.1 - x.2) / 2)
    else Sum.inr ((x.1 + x.2) / 2, (x.1 - x.2) / 2)
  left_inv s := by
    rcases s with ⟨p, q⟩ | ⟨p, q⟩
    · have h : (p + q + (p - q)) % 2 = 0 := by omega
      have h1 : (p + q + (p - q)) / 2 = p := by omega
      have h2 : (p + q - (p - q)) / 2 = q := by omega
      show (if (p + q + (p - q)) % 2 = 0 then Sum.inl ((p + q + (p - q)) / 2, (p + q - (p - q)) / 2)
        else Sum.inr ((p + q + (p - q)) / 2, (p + q - (p - q)) / 2)) = Sum.inl (p, q)
      rw [if_pos h, h1, h2]
    · have h : ¬ (p + q + 1 + (p - q)) % 2 = 0 := by omega
      have h1 : (p + q + 1 + (p - q)) / 2 = p := by omega
      have h2 : (p + q + 1 - (p - q)) / 2 = q := by omega
      show (if (p + q + 1 + (p - q)) % 2 = 0 then Sum.inl ((p + q + 1 + (p - q)) / 2, (p + q + 1 - (p - q)) / 2)
        else Sum.inr ((p + q + 1 + (p - q)) / 2, (p + q + 1 - (p - q)) / 2)) = Sum.inr (p, q)
      rw [if_neg h, h1, h2]
  right_inv x := by
    rcases x with ⟨m, n⟩
    by_cases h : (m + n) % 2 = 0
    · show Sum.elim (fun p : ℤ × ℤ => (p.1 + p.2, p.1 - p.2)) (fun p : ℤ × ℤ => (p.1 + p.2 + 1, p.1 - p.2))
        (if (m + n) % 2 = 0 then Sum.inl ((m + n) / 2, (m - n) / 2)
          else Sum.inr ((m + n) / 2, (m - n) / 2)) = (m, n)
      rw [if_pos h]
      show ((m + n) / 2 + (m - n) / 2, (m + n) / 2 - (m - n) / 2) = (m, n)
      rw [Prod.mk.injEq]
      constructor <;> omega
    · show Sum.elim (fun p : ℤ × ℤ => (p.1 + p.2, p.1 - p.2)) (fun p : ℤ × ℤ => (p.1 + p.2 + 1, p.1 - p.2))
        (if (m + n) % 2 = 0 then Sum.inl ((m + n) / 2, (m - n) / 2)
          else Sum.inr ((m + n) / 2, (m - n) / 2)) = (m, n)
      rw [if_neg h]
      show ((m + n) / 2 + (m - n) / 2 + 1, (m + n) / 2 - (m - n) / 2) = (m, n)
      rw [Prod.mk.injEq]
      constructor <;> omega

theorem intPairSumEquiv_inl (p : ℤ × ℤ) : IntPairSumEquiv (Sum.inl p) = (p.1 + p.2, p.1 - p.2) := rfl
theorem intPairSumEquiv_inr (p : ℤ × ℤ) : IntPairSumEquiv (Sum.inr p) = (p.1 + p.2 + 1, p.1 - p.2) := rfl

theorem thetaCharDeriv_zero_eq_jacobiTheta : ThetaCharDeriv 0 a u τ = exp (2 * π * I * a * u + π * I * a ^ 2 * τ) * jacobiTheta₂ (u + a * τ) τ := by
  simp only [ThetaCharDeriv, jacobiTheta₂, pow_zero, one_mul, thetaTerm_eq_cexp_mul_jacobiTheta_term]
  exact tsum_mul_left

theorem theta_characteristic_add (b : ℂ) : ThetaCharDeriv 0 (a + b) u τ = exp (2 * π * I * b * u + π * I * b ^ 2 * τ) * ThetaCharDeriv 0 a (u + b * τ) τ := by
  simp only [ThetaCharDeriv, pow_zero, one_mul]
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [jt]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem thetaCharDeriv_add_intCast (m : ℤ) : ThetaCharDeriv k (a + m) u τ = ThetaCharDeriv k a u τ := by
  unfold ThetaCharDeriv
  conv_rhs => rw [← (Equiv.addRight m).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.coe_addRight, Int.cast_add, jt]
  rw [show (n : ℂ) + (a + m) = n + m + a by ring]

theorem thetaDeriv_add_int (m : ℤ) : ThetaCharDeriv k a (u + m) τ = exp (2 * π * I * a * m) * ThetaCharDeriv k a u τ := by
  unfold ThetaCharDeriv
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [jt]
  have e : cexp (2 * π * I * (n + a) * (u + m) + π * I * (n + a) ^ 2 * τ) =
      cexp (2 * π * I * a * m) * cexp (2 * π * I * (n + a) * u + π * I * (n + a) ^ 2 * τ) := by
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n * m, by push_cast; ring⟩
  rw [e]
  ring

theorem thetaCharDeriv_neg : ThetaCharDeriv k a (-u) τ = (-1) ^ k * ThetaCharDeriv k (-a) u τ := by
  unfold ThetaCharDeriv
  conv_rhs => rw [← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.neg_apply, Int.cast_neg, jt]
  have hexp : cexp (2 * π * I * (n + a) * -u + π * I * (n + a) ^ 2 * τ) =
      cexp (2 * π * I * (-n + -a) * u + π * I * (-n + -a) ^ 2 * τ) := by
    congr 1
    ring
  have hpow : (2 * π * I * (-n + -a) : ℂ) ^ k = (-1) ^ k * (2 * π * I * (n + a)) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  have hk : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hexp, hpow]
  linear_combination (-((2 * π * I * (n + a)) ^ k *
    cexp (2 * π * I * (-n + -a) * u + π * I * (-n + -a) ^ 2 * τ))) * hk

theorem thetaCharDeriv_zero_addition_formula (h : 0 < τ.im) : ThetaCharDeriv 0 a (u + v) τ * ThetaCharDeriv 0 a (u - v) τ =
    ThetaCharDeriv 0 a (2 * u) (2 * τ) * ThetaCharDeriv 0 0 (2 * v) (2 * τ) + ThetaCharDeriv 0 (a + 1 / 2) (2 * u) (2 * τ) * ThetaCharDeriv 0 (1 / 2) (2 * v) (2 * τ) := by
  have h2 : 0 < (2 * τ).im := by
    rw [show (2 * τ).im = 2 * τ.im by simp]
    linarith
  simp only [ThetaCharDeriv, pow_zero, one_mul]
  rw [tsum_mul_tsum_of_summable_norm (summable_norm_thetaTerm₂ h) (summable_norm_thetaTerm₂ h),
    tsum_mul_tsum_of_summable_norm (summable_norm_thetaTerm₂ h2) (summable_norm_thetaTerm₂ h2),
    tsum_mul_tsum_of_summable_norm (summable_norm_thetaTerm₂ h2) (summable_norm_thetaTerm₂ h2)]
  have hF : Summable (fun z : ℤ × ℤ => jt a (u + v) τ z.1 * jt a (u - v) τ z.2) :=
    summable_mul_of_summable_norm (summable_norm_thetaTerm₂ h) (summable_norm_thetaTerm₂ h)
  have hFe := IntPairSumEquiv.summable_iff.mpr hF
  conv_lhs => rw [← IntPairSumEquiv.tsum_eq]
  rw [Summable.tsum_sum (f := fun c => jt a (u + v) τ (IntPairSumEquiv c).1 * jt a (u - v) τ (IntPairSumEquiv c).2)
    (by exact hFe.comp_injective Sum.inl_injective) (by exact hFe.comp_injective Sum.inr_injective)]
  refine congrArg₂ (· + ·) (tsum_congr fun p => ?_) (tsum_congr fun p => ?_)
  · show jt a (u + v) τ (IntPairSumEquiv (Sum.inl p)).1 * jt a (u - v) τ (IntPairSumEquiv (Sum.inl p)).2 = _
    rw [intPairSumEquiv_inl]
    simp only [jt]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · show jt a (u + v) τ (IntPairSumEquiv (Sum.inr p)).1 * jt a (u - v) τ (IntPairSumEquiv (Sum.inr p)).2 = _
    rw [intPairSumEquiv_inr]
    simp only [jt]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring

end MumfordTateTateForms.LG
