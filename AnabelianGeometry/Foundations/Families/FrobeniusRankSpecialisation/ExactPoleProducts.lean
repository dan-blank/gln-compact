import Mathlib
import AnabelianGeometry.Foundations.Families.CurveModels.AbstractModel
import AnabelianGeometry.Foundations.Families.FrobeniusRankSpecialisation.MatrixRankBaseChange
import AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.Statements
import AnabelianGeometry.Foundations.Curves.PoleOrders.PoleDivisorDegree
import AnabelianGeometry.Foundations.Curves.DivisorNormalForm.BasePoints
import AnabelianGeometry.Foundations.Families.CurveModels.PrincipalDivisorFamilies
import AnabelianGeometry.Foundations.Curves.PoleNumbers.PoleOrderDivisors

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem poleEx_zero_one (hF : IsFunField k F) (c : HPlace k F) : PoleEx c 0 (1 : F) := by
  refine ⟨?_, fun h => one_ne_zero (PoleOrderDivisor.riemannRochSpace_neg_one hF c (by simpa using h))⟩
  have := PoleOrderDivisor.one_mem_zero hF (k := k) (F := F)
  simpa using this

theorem exactPole_pow (hF : IsFunField k F) {c : HPlace k F} {d : ℕ} {f : F} (hf : PoleEx c d f) (e : ℕ) :
    PoleEx c (d * e) (f ^ e) := by
  induction e with
  | zero => simpa using poleEx_zero_one hF c
  | succ e ih => rw [pow_succ, mul_add, mul_one]; exact PoleOrderDivisor.poleEx_mul hF ih hf

end

end HR
end G
end PadicSections
