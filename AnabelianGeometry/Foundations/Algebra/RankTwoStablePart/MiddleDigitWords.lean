import AnabelianGeometry.Foundations.Algebra.PolynomialModel.Defs
import AnabelianGeometry.Foundations.Algebra.PolynomialContraction.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def PolyWordOperator (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (u : List (SiV X)) :
    Module.End (BaseWittLevelRing X om κ) (BaseWittLevelRing X om κ)[X] :=
  u.foldl (fun B d => TVk X om κ d * B) 1

end Hzk
end G
end PadicSections
