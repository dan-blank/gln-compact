import ZilberPink.Shimura.HermitianDomains.CartanDecomposition

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {L : LieLat n} {y y' z Y b : Fin n → ℝ}

variable (h : y ∈ pts L)
include h
theorem same (k : z ∈ pts L) (t : tht L z = tht L y) (d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det ≠ 0) : z = y := by
  have c := ad_bracket_eq_commutator (L := L) y z
  rw [bracket_eq_zero_of_cartanInvolution_fixed h (t ▸ involution_mulVec_self), ad_0] at c
  have s : ad L ℝ z ^ 2 = ad L ℝ y ^ 2 := smul_right_injective _ two_ne_zero (add_left_cancel t)
  have a := h.1
  have a' := k.1
  have : (ad L ℝ y - ad L ℝ z) ^ 2 = 0 := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_left_cancel (by
    generalize ad L ℝ y = A at *
    generalize ad L ℝ z = B at *
    rw [show (A - B) ^ 2 = 2 * (A ^ 2 - A * B) by linear_combination (norm := noncomm_ring) s - c]
    linear_combination (norm := noncomm_ring) 8 * (A * a) - 4 * (a * B) + 4 * (A * B * s) - 4 * (A * a') + 4 * (A * c * B) +
      4 * (A ^ 2 * s))
  by_contra q
  have r := (cartanForm_posDef h).dotProduct_mulVec_pos (sub_ne_zero.2 (Ne.symm q))
  rw [qf, neg_mulVec, ← mulVec_mulVec, mulVec_sub (tht L y), involution_mulVec_self, ← t, involution_mulVec_self, dotProduct_neg, star_trivial, killingMatrix_eq_trace_ad_mul_ad, ad_sub,
    ← pow_two, this, trace_zero, neg_zero] at r
  exact r.false
end ShimuraZilberPink.L
