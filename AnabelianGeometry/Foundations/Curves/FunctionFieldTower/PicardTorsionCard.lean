import Mathlib
import AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic
import AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part01

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

namespace PicZeroTorsionComparison

variable {k F : Type} [Field k] [Field F] [Algebra k F] (hG : AlgClosedFunctionFieldProperties k (F := F)) (n : ℕ)

include hG in
theorem mk_eq_iff (a b : DegreeZeroDivisors k F) :
    (QuotientAddGroup.mk a : PicardZero k F) = QuotientAddGroup.mk b ↔
      IsPrincipalValuationDivisor₂ (tDiv k ((a : HDiv k F) - (b : HDiv k F))) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, hG.isPrincipalIff, ← (Prin k F).neg_mem_iff]
  have : (((-a + b : DegreeZeroDivisors k F)) : HDiv k F) = -((a : HDiv k F) - (b : HDiv k F)) := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]; abel
  rw [this, neg_neg]

end PicZeroTorsionComparison

end G
end PadicSections

end
