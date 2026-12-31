import AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.MiddleDigitWords
import AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.Part01

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def WordImageLattice (X : Src K) (om : TeichmullerMapData X.k p) (j : ℕ) (u : List (SiV X)) :
    Submodule (BaseWittLevelRing X om (j + 1)) (BaseWittLevelRing X om (j + 1))[X] :=
  ((TargetPolynomialModel X om).L (j + 1)).map (PolyWordOperator X om (j + 1) u)

variable (X : Src K) (om : TeichmullerMapData X.k p) (hA : (TargetPolynomialModel X om).IsNonemptyWordModel) (j : ℕ) (u : List (SiV X)) (hu : u ≠ [])
  (hE : ∀ x : (BaseWittLevelRing X om (j + 1))[X], x ∈ (TargetPolynomialModel X om).L (j + 1) →
    PolyWordOperator X om (j + 1) u (PolyWordOperator X om (j + 1) u x) = PolyWordOperator X om (j + 1) u x)
  (hS1 : TruncatedWittModel.StabOn ((TargetPolynomialModel X om).ModelWordOperator 1 u) ((TargetPolynomialModel X om).L 1) = SpanXXSq (BaseWittLevelRing X om 1))

end Hzk
end G
end PadicSections
