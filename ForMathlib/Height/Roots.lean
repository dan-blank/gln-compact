import ForMathlib.Height.Combination
import ForMathlib.Polynomial.Homogeneous.Direction
import ForMathlib.Polynomial.Norm.Growth
import ForMathlib.Valuation.AbsoluteValue.Basic
import ForMathlib.Valuation.Gauss.Norm
import ForMathlib.Valuation.IntegralClosure.Basic

open Function Real NumberField IntermediateField

namespace Polynomial

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {α : K} {N : ℕ}

theorem absLogHeight₁_le_of_isRoot {P : K[X]} (hP : P ≠ 0) (root : P.IsRoot α) :
    absLogHeight₁ α ≤
      absLogHeight (fun i : Fin (P.natDegree + 1) ↦ P.coeff i) + log P.natDegree := by
  set d := P.natDegree with hd
  have d_pos : 0 < d := natDegree_pos_iff_degree_pos.2 (degree_pos_of_root hP root)
  let a (i : Fin (d + 1)) := P.coeff i
  let c (i : Fin d) := a i.castSucc / a (.last d)
  have pow_eq : ∑ i, c i * α ^ (i : ℕ) = -α ^ d := by
    rw [IsRoot, eval_eq_sum_range, Finset.sum_range_succ, Finset.sum_range,
      add_eq_zero_iff_eq_neg] at root
    simp [c, a, d, div_mul_eq_mul_div, ← Finset.sum_div, root, neg_div, hP]
  have c_le : affineLogHeight c ≤ absLogHeight a := affineLogHeight_div_le_absLogHeight a _ _
  have powers_le : affineLogHeight (fun i : Fin d ↦ α ^ (i : ℕ)) ≤ (d - 1) * absLogHeight₁ α := by
    grw [affineLogHeight_powers_le α fun i : Fin d ↦ Nat.le_sub_one_of_lt i.2, Nat.cast_pred d_pos]
  have le : d * absLogHeight₁ α ≤ absLogHeight a + (d - 1) * absLogHeight₁ α + log d := by
    grw [← absLogHeight₁_pow, ← absLogHeight₁_neg, ← pow_eq, absLogHeight₁_sum_le_affineLogHeight,
      affineLogHeight_mul_le, c_le, powers_le, Fintype.card_fin]
  linarith

end Polynomial
