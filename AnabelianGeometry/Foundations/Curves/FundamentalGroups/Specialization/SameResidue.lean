import Mathlib
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace ConstantPointResidues

variable {Om F : Type} [Field Om] [Field F] [Algebra Om F]

theorem div_mem (O : ValuationSubring Om) (fO : O[X]) {a : Om} (ha : a ≠ 0) (hi : a⁻¹ ∈ O)
    (N : ℕ) (hN : fO.natDegree ≤ N) :
    eval a (fO.map (algebraMap O Om)) / a ^ N ∈ O := by
  have hd : (fO.map (algebraMap O Om)).natDegree < N + 1 :=
    lt_of_le_of_lt ((natDegree_map_le).trans hN) (Nat.lt_succ_self N)
  rw [eval_eq_sum_range' hd, Finset.sum_div]
  refine sum_mem fun i hi' => ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
  have e : (fO.map (algebraMap O Om)).coeff i * a ^ i / a ^ N =
      (fO.map (algebraMap O Om)).coeff i * a⁻¹ ^ (N - i) := by
    have : a ^ N = a ^ i * a ^ (N - i) := by rw [← pow_add, Nat.add_sub_cancel' hiN]
    rw [this, inv_pow]; field_simp
  rw [e, coeff_map]
  exact mul_mem (fO.coeff i).2 (pow_mem hi _)

end ConstantPointResidues
end K
end PadicSections

end
