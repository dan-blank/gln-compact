import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PadicLogLimitEstimates

open Filter Topology

section Ultra

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem expand (w : K) (m : ℕ) (hw : ‖w‖ ≤ 1) :
    ‖(1 + w) ^ m - 1 - (m : K) * w‖ ≤ ‖w‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have key : (1 + w) ^ (m + 1) - 1 - ((m + 1 : ℕ) : K) * w
        = (1 + w) * ((1 + w) ^ m - 1 - (m : K) * w) + (m : K) * w ^ 2 := by
      push_cast; ring
    rw [key]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      have h1 : ‖1 + w‖ ≤ 1 :=
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) hw)
      calc ‖1 + w‖ * ‖(1 + w) ^ m - 1 - (m : K) * w‖ ≤ 1 * ‖w‖ ^ 2 :=
            mul_le_mul h1 ih (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [norm_mul, norm_pow]
      calc ‖(m : K)‖ * ‖w‖ ^ 2 ≤ 1 * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one K m) (by positivity)
        _ = _ := one_mul _

theorem step (z : K) (l : ℕ) (hz : ‖z - 1‖ ≤ 1) :
    ‖z ^ l - 1 - (l : K) * (z - 1)‖ ≤ ‖z - 1‖ ^ 2 := by
  have := expand (z - 1) l hz
  simpa using this

theorem step_norm (z : K) (l : ℕ) (hz : ‖z - 1‖ ≤ 1) :
    ‖z ^ l - 1‖ ≤ max (‖(l : K)‖ * ‖z - 1‖) (‖z - 1‖ ^ 2) := by
  have e : z ^ l - 1 = (l : K) * (z - 1) + (z ^ l - 1 - (l : K) * (z - 1)) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (step z l hz))
  rw [norm_mul]

end Ultra

section Gen

variable {K : Type*} [NormedField K]

def sq (l : ℕ) (x : K) (n : ℕ) : K := (x ^ (l ^ n) - 1) / (l : K) ^ n

end Gen

end PadicLogLimitEstimates
end G
end PadicSections
