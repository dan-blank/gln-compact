import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DefectlessStatements

noncomputable section

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V

def PlaceReductionSurjective : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (W : HPlace (IsLocalRing.ResidueField O) Fb), ∃ (V : HPlace E F) (hV : V.deg = 1),
      G.redPt2 h V hV = W

def RegularFunctionLiftsToDisc : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) → ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (_ : G.DegreeOnePlaceReductionUnique)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) (s : Fb), s ∈ W.1 →
      ∃ t ∈ G.discRing2 W, G.red t = s

end Z
end G
end PadicSections
