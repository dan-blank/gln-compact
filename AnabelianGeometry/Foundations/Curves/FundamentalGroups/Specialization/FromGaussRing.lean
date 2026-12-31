import Mathlib
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.SplitDiscs
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.SameResidue
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.ActionAndCocycle
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.InvolutionIsMinusOne

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace InertiaActionGluing

section Gen
variable {K : Type} [Field K] (U : ValuationSubring K)

theorem lt_one_iff (z : K) : U.valuation z < 1 ↔ z ∈ U ∧ (z = 0 ∨ z⁻¹ ∉ U) := by
  constructor
  · intro h
    refine ⟨(U.valuation_le_one_iff _).1 h.le, ?_⟩
    by_cases hz : z = 0
    · exact Or.inl hz
    · right; intro hi
      have h1 : U.valuation z * U.valuation z⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hz, map_one]
      have h2 : U.valuation z * U.valuation z⁻¹ ≤ U.valuation z :=
        mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 hi)
      rw [h1] at h2
      exact absurd h (not_lt.2 h2)
  · rintro ⟨hz, h0 | hi⟩
    · simp [h0]
    · refine lt_of_le_of_ne ((U.valuation_le_one_iff _).2 hz) fun he => hi ?_
      rw [← U.valuation_le_one_iff, map_inv₀, he, inv_one]

variable {U}

end Gen

end InertiaActionGluing
end K
end PadicSections

end
