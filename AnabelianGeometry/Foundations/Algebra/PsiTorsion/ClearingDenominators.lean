import AnabelianGeometry.Foundations.Algebra.PsiOperator.ThetaSurjective

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ThetaImageClearingDenominators

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan ThetaStableTorsionSubmodule FrobeniusIterateAeval PsiIterateDenominator

variable {X : FrobeniusLevelData}

theorem E_eq : X.Dt.y * X.EvalAtCoordinate X.D0 = aeval X.Dt.y (Polynomial.X * X.D0) := by
  rw [Dy_eq_aeval, map_mul, aeval_X]

end ThetaImageClearingDenominators
end Hzk
end G
end PadicSections
