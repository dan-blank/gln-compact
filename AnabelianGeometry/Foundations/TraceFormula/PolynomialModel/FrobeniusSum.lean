import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.UltrametricCongruence
import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.TeichmullerPowerSums
import AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.WordOperator
import AnabelianGeometry.Foundations.Algebra.PolynomialModel.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusInvariantSum

open Polynomial KummerReductionSourceData PadicNormCongruence TeichmullerPowerSums WordOperatorPolynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

theorem geo (Q m : ℕ) (hQ : 1 ≤ Q) :
    (Q - 1) * (∑ j ∈ Finset.range m, Q ^ j) + 1 = Q ^ m := by
  obtain ⟨Q0, rfl⟩ : ∃ Q0, Q = Q0 + 1 := ⟨Q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ]
    ring

end FrobeniusInvariantSum
end Hzk
end G
end PadicSections
