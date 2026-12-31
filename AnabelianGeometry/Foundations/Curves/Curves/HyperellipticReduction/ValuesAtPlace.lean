import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace K
namespace PlaceFunctionValue

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

def Val (V : PadicSections.B.HPlace K F) (z : F) (α : K) : Prop := V.1.valuation (z - algebraMap K F α) < 1

theorem cval (V : PadicSections.B.HPlace K F) {c : K} (hc : c ≠ 0) : V.1.valuation (algebraMap K F c) = 1 := by
  have h1 : algebraMap K F c ∈ V.1 := V.2.1 c
  have h2 : (algebraMap K F c)⁻¹ ∈ V.1 := by rw [← map_inv₀]; exact V.2.1 _
  have hc' : algebraMap K F c ≠ 0 := by simpa using hc
  have e : V.1.valuation (algebraMap K F c) * V.1.valuation (algebraMap K F c)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc', map_one]
  refine le_antisymm ((V.1.valuation_le_one_iff _).2 h1) ?_
  calc (1 : _) = _ := e.symm
    _ ≤ V.1.valuation (algebraMap K F c) := mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2 h2)

theorem uniq {V : PadicSections.B.HPlace K F} {z : F} {α β : K} (h1 : Val V z α) (h2 : Val V z β) : α = β := by
  by_contra hne
  have e : algebraMap K F (α - β) = (z - algebraMap K F β) - (z - algebraMap K F α) := by
    rw [map_sub]; ring
  have h3 : V.1.valuation (algebraMap K F (α - β)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt h2 h1)
  rw [cval V (sub_ne_zero.2 hne)] at h3
  exact lt_irrefl _ h3

end PlaceFunctionValue
end K
end PadicSections

end
