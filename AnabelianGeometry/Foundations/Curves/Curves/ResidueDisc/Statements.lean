import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

noncomputable section

namespace PadicSections
namespace K

open B V

def ResidueDiscUnitZeros : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 E O → ∀ (G : GoodRed E O F Fb), G.NoDefect → G.DegreeOnePlaceReductionUnique →
    ∀ (W : HPlace (IsLocalRing.ResidueField O) Fb) (u : F), u ∈ G.A → G.A.valuation u = 1 →
    (∀ V : HPlace E F, G.RedAt V W → u ∈ V.1) →
    G.red u ∈ W.1 ∧ ((∃ V : HPlace E F, G.RedAt V W ∧ V.1.valuation u < 1) →
      W.1.valuation (G.red u) < 1) ∧
    (IsUnif W (G.red u) → ∃ V : HPlace E F, G.RedAt V W ∧ IsUnif V u ∧
      ∀ V' : HPlace E F, G.RedAt V' W → V'.1.valuation u < 1 → V' = V)

end K
end PadicSections
