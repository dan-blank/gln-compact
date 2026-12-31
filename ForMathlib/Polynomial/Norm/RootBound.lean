import ForMathlib.LinearAlgebra.Determinant.Bounds

open Finset

namespace Polynomial

variable {K : Type*} [NormedField K] {p : K[X]} {a x y : K} {ε : ℝ}

theorem Monic.exists_norm_pow_le_of_isRoot (hp : p.Monic) (hy : p.IsRoot y) :
    ∃ j < p.natDegree, ‖y‖ ^ (p.natDegree - j) ≤ 2 ^ (p.natDegree - j) * ‖p.coeff j‖ := by
  by_contra! small
  set n := p.natDegree
  have hn : 0 < n := natDegree_pos_iff_degree_pos.2 (degree_pos_of_root hp.ne_zero hy)
  have pos : 0 < ‖y‖ ^ n := (small 0 hn).trans_le' (by positivity)
  have term_le (j) (hj : j ∈ range n) : 2 ^ n * ‖p.coeff j * y ^ j‖ ≤ 2 ^ j * ‖y‖ ^ n := by
    grw [← pow_sub_mul_pow 2 (mem_range_le hj), ← pow_sub_mul_pow ‖y‖ (mem_range_le hj),
      ← small j (mem_range.1 hj), norm_mul, norm_pow]
    exact le_of_eq (by ring)
  rw [IsRoot, eval_eq_sum_range, sum_range_succ, hp.coeff_natDegree, one_mul,
    add_eq_zero_iff_neg_eq] at hy
  have le : 2 ^ n * ‖y‖ ^ n ≤ (∑ j ∈ range n, 2 ^ j) * ‖y‖ ^ n := by
    grw [sum_mul, ← sum_le_sum term_le, ← mul_sum, ← norm_sum_le, ← norm_pow, ← hy, norm_neg]
  rw [geom_sum_eq (by norm_num)] at le
  linarith

end Polynomial
