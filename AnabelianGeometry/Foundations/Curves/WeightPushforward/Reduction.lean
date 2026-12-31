import Mathlib
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus
import AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.Defs

noncomputable section

namespace PadicSections
namespace G
namespace CcGEightB

open B HR

theorem u_add (PP : ValuationSubring Qb) (x y : UnitsGroupRing₂) : uMap PP (x + y) = uMap PP x + uMap PP y := by
  classical
  unfold uMap
  rw [MonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun z => ?_) (fun z n₁ n₂ => ?_)
  · split_ifs <;> simp
  · split_ifs <;> simp [MonoidAlgebra.single_add]

theorem u_zero (PP : ValuationSubring Qb) : uMap PP 0 = 0 := by
  unfold uMap; simp

theorem u_neg (PP : ValuationSubring Qb) (x : UnitsGroupRing₂) : uMap PP (-x) = -uMap PP x := by
  rw [eq_neg_iff_add_eq_zero, ← u_add, neg_add_cancel, u_zero]

theorem u_sub (PP : ValuationSubring Qb) (x y : UnitsGroupRing₂) : uMap PP (x - y) = uMap PP x - uMap PP y := by
  rw [sub_eq_add_neg, u_add, u_neg, ← sub_eq_add_neg]

theorem u_single_nonunit (PP : ValuationSubring Qb) (a : Qbˣ) (h : PP.valuation (a : Qb) ≠ 1) :
    uMap PP (MonoidAlgebra.single a (1 : ℤ)) = 0 := by
  unfold uMap
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · simp [h]
  · split_ifs <;> simp

end CcGEightB
end G
end PadicSections

end
