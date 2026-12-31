import AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.Letters

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def PsiIterate (X : Src K) (om : TeichmullerMapData X.k p) : ∀ j, (BaseWittLevelRing X om (j + 1))[X] → (BaseWittLevelRing X om 1)[X]
  | 0, x => x
  | j + 1, x => PsiIterate X om j (psiLevelDescent X om (j + 1) x)

end Hzk
end G
end PadicSections
