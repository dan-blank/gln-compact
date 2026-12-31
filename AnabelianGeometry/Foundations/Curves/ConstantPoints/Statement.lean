import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.BaseAndTower
import AnabelianGeometry.Foundations.Curves.GoodReductionUniqueness.ReductionOfPlaces
import AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne
import AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.ReductionDegreeZero
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def GenericPlaceUnique : Prop :=
  ∀ (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F], IsBaseChangeFunctionField k L A F →
    ∀ P Q : HPlace A F,
      (∀ a : L, P.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1) →
      (∀ a : L, Q.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1) → P = Q

end G
end PadicSections
