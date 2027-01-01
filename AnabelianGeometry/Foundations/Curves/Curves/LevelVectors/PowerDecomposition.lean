import Mathlib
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

namespace PadicSections
namespace K
open PadicSections.B PadicSections.O PadicSections.Z

theorem frobenius_uniformizerPowersSpan_holds (q : ℕ) : FrobeniusUniformizerPowersSpan.{0} q :=
  frobeniusUniformizerPowersSpanImplication_holds.{0} q (frobeniusRankLeImplication_holds.{0} q (finiteOverTranscendentalUnconditional_holds.{0} q)) (frobeniusNonPowerPowersIndepUnconditional_holds.{0} q)
    (uniformizerNotQthPowerUnconditional_holds.{0} q)

theorem valueZPowUniformizer_holds (q : ℕ) : ValueZPowUniformizer.{0} q :=
  valueZPowUniformizerImplication_holds.{0} q (placesDiscreteImplication_holds.{0} q (placeHasTranscendentalUnconditional_holds.{0} q) (finiteOverTranscendentalUnconditional_holds.{0} q)
    (valueCosetsBoundUnconditional_holds.{0} q) (discreteOfCosetBoundUnconditional_holds.{0} q))

theorem frobeniusTermOrderGe_holds (q : ℕ) : FrobeniusTermOrderGe.{0} q := frobeniusTermOrderGeImplication_holds.{0} q (valueZPowUniformizer_holds q)

theorem infiniteOrderEqZero_holds (q : ℕ) : InfiniteOrderEqZero.{0} q := infiniteOrderEqZeroImplication_holds.{0} q (valueZPowUniformizer_holds q)

end K
end PadicSections
