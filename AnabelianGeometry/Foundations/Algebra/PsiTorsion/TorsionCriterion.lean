import AnabelianGeometry.Foundations.Algebra.PsiTorsion.ThetaIterate

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PsiIterateTorsion

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic FrobeniusIterateAeval ThetaIterateSubring
  PsiOnPowers PsiIterateUnitTerm PsiLocalizedSubring

variable {X : FrobeniusLevelData}

local notation "ψ" => PsiSemilinearData.psi X.Dt

variable {La : Finset X.A} {S : X.A}

end PsiIterateTorsion
end Hzk
end G
end PadicSections
