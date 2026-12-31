import AnabelianGeometry.Foundations.Algebra.PsiTorsion.PsiIterateDivisibility

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ThetaIterateSubring

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan FrobeniusIterateAeval LocalizedSubring PsiOnPowers PsiIterateUnitTerm

variable {X : FrobeniusLevelData}

local notation "ψ" => PsiSemilinearData.psi X.Dt

variable {La : Finset X.A} {S : X.A}

end ThetaIterateSubring
end Hzk
end G
end PadicSections
