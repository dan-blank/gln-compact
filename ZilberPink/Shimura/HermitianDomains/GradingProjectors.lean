import ZilberPink.Shimura.HermitianDomains.KillingForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ShimuraZilberPink.L
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H H' W g g' : 𝔸}

def pmH (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H + H * H)
def plH (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H * H - H)
theorem H_pl (h : H * H * H = H) : H * plH H = -plH H := by
  linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem lower (h : H * H * H = H) (e : H * W - W * H = -W) : W * plH H = 0 ∧ pmH H * W = 0 ∧ W ^ 3 = 0 := by
  have k1 : W * plH H = 0 := by
    linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + H * H * e + H * e * (H - 1) + e * (H - 1) * (H - 1) - e)
  have k2 : W * W * H = W * W := by
    linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      W * k1 - k1 * W + (2 : ℂ)⁻¹ • (W * H * e + W * e * (H - 1) - W * e)
  refine ⟨k1, ?_, ?_⟩
  · linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + e * H * H + (H + 1) * e * H + (H + 1) * (H + 1) * e - e)
  · linear_combination (norm := noncomm_ring) W * k2 - k2 * W + W * W * e
theorem fil (h : H * H * H = H) (e : H * H' - H' * H = H - H') : pmH H * pmH H' = pmH H ∧ plH H' * plH H = plH H := by
  obtain ⟨k1, k2, -⟩ := lower (W := H' - H) h (by linear_combination (norm := noncomm_ring) e)
  have a : pmH H * H' = pmH H := by
    linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) k2 + (2 : ℂ)⁻¹ • h
  have b : H' * plH H = -plH H := by
    linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) k1 + (2 : ℂ)⁻¹ • h
  generalize pmH H = P at a ⊢
  generalize plH H = Q at b ⊢
  constructor
  · linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (a + a * H' + a)
  · linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (H' * b - b - b)
theorem commutator_eq_sub_swap (e : H * H' - H' * H = H - H') : H' * H - H * H' = H' - H := by rw [← neg_sub, e, neg_sub]
theorem projPlus_conj (e : g' * g = 1) : plH (g * H * g') = g * plH H * g' := by
  linear_combination (norm := (simp only [pmH, plH, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
end ShimuraZilberPink.L
