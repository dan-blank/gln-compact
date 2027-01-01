import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne
import AnabelianGeometry.Foundations.Curves.DivisorLifting.PrincipalDivisors

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem redPt2_eq_of_redAt (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) {V : HPlace E F}
    (hV : V.deg = 1) {W : HPlace (IsLocalRing.ResidueField O) Fb} (hW : G.RedAt V W) :
    G.redPt2 h V hV = W :=
  (h V hV).2 _ _ (h V hV).1.choose_spec.1 hW

end

end G
end PadicSections
