import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DefectlessStatements

noncomputable section

namespace PadicSections
namespace Z

open B V

def PlaceReductionSurjective₂ : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O → PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (W : HPlace (IsLocalRing.ResidueField O) Fb), ∃ (V : HPlace E F) (hV : V.deg = 1),
      G.redPt2 h V hV = W

end Z
end PadicSections
