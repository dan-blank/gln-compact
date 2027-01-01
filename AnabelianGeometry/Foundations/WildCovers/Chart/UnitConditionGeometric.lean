import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import AnabelianGeometry.Foundations.WildCovers.Frame.CurveData
import AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.RankOne
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import AnabelianGeometry.Foundations.OrdinaryCovers.LiftingForms.ReductionOfPlacesSurjective
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Implications
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.DecompositionUniqueness
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.Minimum
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusCharacterisation
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusIntegralDerivative
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusUniformizerDifferential
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.UniformizerNotPower
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusIndependence
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusBasis
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.DiscreteOfBound
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.ValueGroupCosets
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FiniteOverAdjoin
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusRank
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.WildCovers.NonTorsion.GeometricStages

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B PadicSections.Z PadicSections.O

theorem derivIntegralOfIntegral_holds (q : ℕ) : DerivIntegralOfIntegral.{0} q := by
  have hFA := finiteOverTranscendentalUnconditional_holds.{0} q
  have hF := frobeniusUniformizerPowersSpanImplication_holds.{0} q (frobeniusRankLeImplication_holds.{0} q hFA) (frobeniusNonPowerPowersIndepUnconditional_holds.{0} q)
    (uniformizerNotQthPowerUnconditional_holds.{0} q)
  have hDA := placesDiscreteImplication_holds.{0} q (placeHasTranscendentalUnconditional_holds.{0} q) hFA (valueCosetsBoundUnconditional_holds.{0} q)
    (discreteOfCosetBoundUnconditional_holds.{0} q)
  have hD := valueZPowUniformizerImplication_holds.{0} q hDA
  exact derivIntegralOfIntegralImplication_holds.{0} q hF hD (frobeniusTermOrderGeImplication_holds.{0} q hD)

end Y
end PadicSections
