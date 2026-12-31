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

theorem aeval_mem {ka F : Type} [Field ka] [Finite ka] [Field F] [Algebra ka F]
    (v : ValuationSubring F) (u : F) (hu : u ∈ v) (P : ka[X]) : aeval u P ∈ v := by
  induction P using Polynomial.induction_on with
  | C c => rw [aeval_C]; exact const_mem v c
  | add p q hp hq => rw [map_add]; exact v.add_mem _ _ hp hq
  | monomial n c _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]
    exact v.mul_mem _ _ (const_mem v c) (v.pow_mem hu _)

end PolynomialEvaluationMembership
end G
end PadicSections
