import Mathlib
import AnabelianGeometry.Foundations.Curves.PointSplitting.ValuationRingLocalization
import AnabelianGeometry.Foundations.Valuations.PlacesAbove.Statement

noncomputable section

namespace PadicSections
namespace G
namespace PolynomialEvaluationMembership

open Polynomial

theorem const_mem {ka F : Type} [Field ka] [Finite ka] [Field F] [Algebra ka F]
    (v : ValuationSubring F) (c : ka) : algebraMap ka F c ∈ v := by
  have := Fintype.ofFinite ka
  have hq : 2 ≤ Fintype.card ka := by
    have := Fintype.one_lt_card (α := ka); omega
  refine KummerReductionSourceData.mem_of_pow_eq_self_of_two_le v _ (Fintype.card ka) hq ?_
  rw [← map_pow, FiniteField.pow_card]

end PolynomialEvaluationMembership
end G
end PadicSections
