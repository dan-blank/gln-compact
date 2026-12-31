import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReductionUniqueness.ReductionOfPlaces
import AnabelianGeometry.Foundations.Valuations.RingOverPlace.Main
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def ConstantGenericPlacesExist : Prop :=
  ∀ (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F], IsBaseChangeFunctionField k L A F →
    (∀ V : HPlace k L, ∃ P : HPlace A F, P.1.comap (algebraMap L F) = V.1) ∧
    ∃ P : HPlace A F, ∀ a : L,
      P.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1

end G
end PadicSections
