import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FrobeniusConjugation

noncomputable section

namespace PadicSections
namespace G
namespace Nf0DfA

open Polynomial

theorem pow_sub_lt {F : Type} [Field F] (u : ValuationSubring F) (a b : F) (ha : a ∈ u) (hb : b ∈ u)
    (hab : u.valuation (a - b) < 1) (n : ℕ) : u.valuation (a ^ n - b ^ n) < 1 := by
  rw [← geom_sum₂_mul, map_mul]
  have hc : (∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) ∈ u :=
    sum_mem fun i _ => mul_mem (pow_mem ha _) (pow_mem hb _)
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((u.valuation_le_one_iff _).2 hc)) hab

variable {K : Type} [Field K]

end Nf0DfA
end G
end PadicSections
