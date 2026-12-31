import Mathlib
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Statements
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CyclicCoverNewForms
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main
import AnabelianGeometry.Foundations.Ordinarity.CartierOperator.CyclicCoverIndependence
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.UniformizerNotPower
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.SeparablePullback
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusIndependence
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.DiscreteOfBound
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.ValueGroupCosets
import AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FiniteOverAdjoin
import AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.PowerDecomposition

namespace PadicSections
namespace Y
open PadicSections.B PadicSections.O PadicSections.Z PadicSections.K

theorem uniformizer_differential_ne_zero_universe_zero : ∀ q : ℕ, PadicSections.Z.DUniformizerNeZero.{0} q := fun q =>
  dUniformizerNeZeroImplication_holds.{0} q (frobenius_uniformizerPowersSpan_holds q) (frobeniusCoeffUniqueImplication_holds.{0} q (frobeniusTermOrderGe_holds q) (infiniteOrderEqZero_holds q))

end Y
end PadicSections
