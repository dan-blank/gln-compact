import AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace TeichmullerPowerSums

open Polynomial KummerReductionSourceData
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

local notation "𝕂" => PadicAlgCl p
local notation "kb" => AlgebraicClosure k

theorem teichmuller_one₂ (om : TeichmullerMapData k p) : om.om 1 = 1 := by
  have h0 : om.om 1 ≠ 0 := by
    obtain ⟨n, hn, h⟩ := om.root 1 one_ne_zero
    intro h1
    rw [h1, zero_pow] at h
    · exact zero_ne_one h
    · have : 2 ≤ p ^ n := (Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt)
      omega
  have h := om.mul 1 1
  rw [mul_one] at h
  have : om.om 1 * 1 = om.om 1 * om.om 1 := by rw [mul_one]; exact h
  exact (mul_left_cancel₀ h0 this).symm

theorem teichmuller_pow (om : TeichmullerMapData k p) (y : kb) (i : ℕ) : om.om (y ^ i) = om.om y ^ i := by
  induction i with
  | zero => simp [teichmuller_one₂]
  | succ i ih => rw [pow_succ, om.mul, ih, pow_succ]

theorem norm_teichmuller_le_one₄ (om : TeichmullerMapData k p) (y : kb) : ‖om.om y‖ ≤ 1 := by
  by_cases hy : y = 0
  · rw [hy, om.zero, norm_zero]; exact zero_le_one
  · obtain ⟨n, hn, h⟩ := om.root y hy
    have hn' : p ^ n - 1 ≠ 0 := by
      have : 2 ≤ p ^ n := (Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt)
      omega
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hn').mp this).le

end TeichmullerPowerSums
end Hzk
end G
end PadicSections
