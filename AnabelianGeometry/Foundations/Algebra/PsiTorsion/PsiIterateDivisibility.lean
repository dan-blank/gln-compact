import AnabelianGeometry.Foundations.Algebra.PsiTorsion.PsiOnSpan

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PsiLocalizedSubring

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic FrobeniusIterateAeval PsiOnPowers PsiIterateUnitTerm
  PsiBaseSubring

variable {X : FrobeniusLevelData}

local notation "ψ" => PsiSemilinearData.psi X.Dt

variable {La : Finset X.A} {S : X.A}

end PsiLocalizedSubring
end Hzk
end G
end PadicSections
