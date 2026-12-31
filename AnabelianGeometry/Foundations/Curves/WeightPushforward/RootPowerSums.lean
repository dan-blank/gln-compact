import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions
import AnabelianGeometry.Foundations.Curves.WeightPushforward.Value

noncomputable section

namespace PadicSections
namespace G
namespace CcGEightCntA

open HR CcGEightB

theorem u_single_unit (PP : ValuationSubring Qb) (a : Qbˣ) (h : PP.valuation (a : Qb) = 1) :
    uMap PP (MonoidAlgebra.single a (1 : ℤ)) = MonoidAlgebra.single (unitResidue₂ PP a h) (1 : ℤ) := by
  unfold uMap
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · simp only [h, dif_pos]
  · split_ifs <;> simp

end CcGEightCntA
end G
end PadicSections

end
