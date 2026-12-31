import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Reciprocity
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.WeightVectors

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂.H
open NumberField ProPGrothendieck.MeasureValuedCocycles Finset Polynomial
section
variable {R : Type} [CommRing R] [IsDomain R] {l : ℕ} [hl : Fact l.Prime] {ζ : R} (z : IsPrimitiveRoot ζ l)
include z
theorem sub_one_pow_mul_prod_geom_sum (t : R) : (ζ - 1) ^ l * ∏ j ∈ range l, (t - ∑ i ∈ range j, ζ ^ i) = (1 + (ζ - 1) * t) ^ l - 1 := by
  have := congrArg (eval (1 + (ζ - 1) * t)) (X_pow_sub_C_eq_prod z hl.out.pos (one_pow l))
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, mul_one] at this
  rw [this, ← card_range l, ← prod_const, card_range, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by rw [mul_sub, mul_geom_sum]; ring
theorem exists_mul_sub_one_eq_sub_one_pow_mul : ∃ b, (l : R) * (ζ - 1) = (ζ - 1) ^ l * b ∧ ∃ b', (l : R) = (ζ - 1) * b' := by
  obtain ⟨b, -, e⟩ := z.self_sub_one_pow_dvd_order (Nat.sub_one_lt hl.out.ne_zero)
  obtain ⟨b', -, e'⟩ := z.self_sub_one_pow_dvd_order hl.out.one_lt
  exact ⟨b, by rw [e, mul_assoc, ← pow_succ, Nat.sub_one_add_one hl.out.ne_zero, mul_comm], b', by rw [e', pow_one, mul_comm]⟩
omit [IsDomain R] in
theorem root_of_unity_sub_one_mem_prime {w : Ideal R} (m : w.IsPrime) (o : (l : R) ∈ w) : ζ - 1 ∈ w := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq hl.out (ζ - 1) 1
  rw [sub_add_cancel, z.pow_eq_one, one_pow] at e
  exact m.mem_of_pow_mem l (by rw [show (ζ - 1) ^ l = -(l * (ζ - 1) * 1 * r) by linear_combination -e]; simpa [mul_assoc] using w.mul_mem_right _ o)
omit [IsDomain R] in
theorem dvd_of_geom_sum_mem_prime {w : Ideal R} (m : w.IsPrime) (o : (l : R) ∈ w) {j : ℕ} (h : ∑ i ∈ range j, ζ ^ i ∈ w) : l ∣ j := by_contra fun n => by
  have : ∑ i ∈ range j, (ζ ^ i - 1) ∈ w := sum_mem fun i _ => w.mem_of_dvd (sub_one_dvd_pow_sub_one ζ i) (root_of_unity_sub_one_mem_prime z m o)
  have := w.sub_mem h this
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_one, sub_sub_cancel] at this
  obtain ⟨a, b, q⟩ := Nat.Coprime.cast (R := R) (hl.out.coprime_iff_not_dvd.2 n)
  exact m.ne_top ((Ideal.eq_top_iff_one _).2 (q ▸ w.add_mem (w.mul_mem_left _ o) (w.mul_mem_left _ this)))
theorem exists_eq_one_add_mul_of_cube_dvd_pow_sub_one [IsIntegrallyClosed R] {u : R} (h : (l : R) ^ 3 ∣ u ^ l - 1) : ∃ t, u = 1 + (ζ - 1) * t ∧ ∀ w : Ideal R, w.IsPrime → (l : R) ∈ w → ∃ j < l, t - ∑ i ∈ range j, ζ ^ i ∈ w := by
  have p0 := sub_ne_zero.2 (z.ne_one hl.out.one_lt)
  obtain ⟨b, e, b', e'⟩ := exists_mul_sub_one_eq_sub_one_pow_mul z
  obtain ⟨c, h⟩ := h
  replace h : u ^ l - 1 = (ζ - 1) ^ l * (l * (b * b' * c)) := by rw [h]; linear_combination (l * b' * c) * e + (l ^ 2 * c) * e'
  let f := algebraMap R (FractionRing R)
  have fi := IsFractionRing.injective R (FractionRing R)
  have q0 : f ζ - 1 ≠ 0 := sub_ne_zero.2 ((z.map_of_injective fi).ne_one hl.out.one_lt)
  have mo := monic_prod_X_sub_C (fun j => ∑ i ∈ range j, ζ ^ i) (range l)
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral R ((f u - 1) / (f ζ - 1)) from ⟨_ - C (l * (b * b' * c)), mo.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 (by
      rw [natDegree_finsetProd_X_sub_C_eq_card, card_range]; exact hl.out.pos))), mul_left_cancel₀ (pow_ne_zero l q0) (by
    have := congrArg f h
    simp only [eval₂_sub, eval₂_finsetProd, eval₂_X, eval₂_C]
    simp only [map_sum, map_pow, map_sub, map_mul f (_ ^ _), map_one] at this ⊢
    rw [mul_sub, sub_one_pow_mul_prod_geom_sum (z.map_of_injective fi), mul_div_cancel₀ _ q0, add_sub_cancel, this, sub_self, mul_zero])⟩)
  have e : u = 1 + (ζ - 1) * t := fi (by rw [map_add, map_mul, ht, map_sub, map_one, mul_div_cancel₀ _ q0, add_sub_cancel])
  refine ⟨t, e, fun w m o => ?_⟩
  rw [e, ← sub_one_pow_mul_prod_geom_sum z] at h
  exact (Ideal.IsPrime.prod_mem_iff.1 (mul_left_cancel₀ (pow_ne_zero l p0) h ▸ w.mul_mem_right _ o)).imp fun _ a => ⟨mem_range.1 a.1, a.2⟩
end
end ProPGrothendieck.NumberFieldCase₂.H
