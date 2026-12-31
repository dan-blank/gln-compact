import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.KummerCoveringDisc.SimpleZeros

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Polynomial Finset

theorem valuation_mul_lt_one_of_mem₇ {F : Type*} [Field F] (U : ValuationSubring F) {a b : F} (ha : U.valuation a < 1) (hb : b ∈ U) :
    U.valuation (a * b) < 1 := by
  rw [map_mul]
  exact mul_lt_one_of_lt_of_le ha ((U.valuation_le_one_iff b).2 hb)

theorem norm_lt_one_of_one_add_pow_prime_eq_one {p : ℕ} [hp : Fact p.Prime] {l : PadicAlgCl p} (hl : (1 + l) ^ p = 1) : ‖l‖ < 1 := by
  have h1 : ‖1 + l‖ = 1 := by
    have := congrArg norm hl
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 this
  have h2 : ‖l‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (1 + l) (-1)
    simpa [h1] using this
  obtain ⟨r, h⟩ := exists_add_pow_prime_eq hp.1 (1 : (Valued.v : Valuation (PadicAlgCl p) NNReal).integer) ⟨l, h2⟩
  have h3 := congrArg Subtype.val h
  have hr : ‖(r : PadicAlgCl p)‖ ≤ 1 := r.2
  push_cast at h3
  have h4 : l ^ p = -(p * l * r) := by linear_combination hl - h3
  have h5 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  refine lt_of_le_of_ne h2 fun h6 => ?_
  have h7 := congrArg norm h4
  rw [norm_pow, norm_neg, norm_mul, norm_mul, h6, one_pow, mul_one] at h7
  exact absurd h7 (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h5 hr).ne'

end ProPGrothendieck.AbsoluteGenusZero.N
