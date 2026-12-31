import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Parts.Part01
import AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.EmbeddingValuationRing
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.NonSpecialPlaces
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

noncomputable section

namespace PadicSections
namespace V

open B

def AlgClosureValuationOverPrimeRankOne : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p : ℕ), p.Prime →
    ∀ O : ValuationSubring (AlgebraicClosure L), O.valuation (p : AlgebraicClosure L) < 1 →
      ∀ x : O, x ≠ 0 → ∀ y ∈ IsLocalRing.maximalIdeal O, ∃ n : ℕ, y ^ n ∈ Ideal.span {x}

end V
end PadicSections
