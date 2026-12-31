import AnabelianGeometry.Foundations.Algebra.PsiOperator.PsiOnLaurentMonomials
import AnabelianGeometry.Foundations.Algebra.PsiOperator.ExpandPowerDivisible
import AnabelianGeometry.Foundations.Algebra.PsiTorsion.TorsionSubmodule

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusIterateAeval

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan ThetaStableTorsionSubmodule PsiOnPowers PsiIterateUnitTerm

variable {X : FrobeniusLevelData}

local notation "ψ" => PsiSemilinearData.psi X.Dt

theorem Dy_eq_aeval (P : Polynomial X.Wk) : X.EvalAtCoordinate P = aeval X.Dt.y P := by
  unfold FrobeniusLevelData.EvalAtCoordinate; rw [aeval_def, eval_map]

end FrobeniusIterateAeval
end Hzk
end G
end PadicSections
