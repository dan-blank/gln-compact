import Mathlib
import AnabelianGeometry.Foundations.LFunctions.ArtinInduction.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace ValuationRingFiniteMembership

theorem mem_of_pow {F : Type} [Field F] (V : ValuationSubring F) (z : F) (n : ℕ)
    (hz : z ^ (n + 2) = z) : z ∈ V := by
  by_cases h0 : z = 0
  · rw [h0]; exact V.zero_mem
  rcases V.mem_or_inv_mem z with h | h
  · exact h
  · have h1 : z ^ (n + 1) = 1 := by
      have : z * z ^ (n + 1) = z * 1 := by rw [mul_one, ← pow_succ']; exact hz
      exact mul_left_cancel₀ h0 this
    have : z = (z⁻¹) ^ n := by
      rw [inv_pow]
      have h2 : z ^ n * z = 1 := by rw [← pow_succ]; exact h1
      exact eq_inv_of_mul_eq_one_right h2
    rw [this]; exact V.pow_mem h n

end ValuationRingFiniteMembership

end G
end PadicSections
