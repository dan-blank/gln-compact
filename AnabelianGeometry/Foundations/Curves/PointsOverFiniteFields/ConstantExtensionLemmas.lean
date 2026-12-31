import Mathlib
import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs
import AnabelianGeometry.Foundations.Curves.WeilBound.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.FiniteFieldReduction
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.Hypotheses

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionComap

open B HR

variable {K : Type} [Field K]

theorem mem_of_pow {E : Type} [Field E] (W : ValuationSubring E) {z : E} {N : ℕ} (hN : 2 ≤ N)
    (hz : z ^ N = z) : z ∈ W := by
  rw [← W.valuation_le_one_iff]
  by_cases h0 : z = 0
  · rw [h0, map_zero]; exact zero_le
  have hv0 : W.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have h1 : W.valuation z ^ (N - 1) = 1 := by
    have := congrArg W.valuation hz
    rw [map_pow] at this
    have h2 : W.valuation z ^ (N - 1) * W.valuation z = 1 * W.valuation z := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, this]
    exact mul_right_cancel₀ hv0 h2
  rw [((pow_eq_one_iff.1 h1).resolve_right (by omega))]

end ConstantExtensionComap
end G
end PadicSections
