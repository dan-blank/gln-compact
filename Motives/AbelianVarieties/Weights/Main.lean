import Motives.AbelianVarieties.Comparison.MostPrimesBound
import Motives.AbelianVarieties.Comparison.SquareRootCancellation
import Motives.AbelianVarieties.Comparison.SumOverPlaces
import Motives.AbelianVarieties.Weights.Purity.Main
import Motives.AbelianVarieties.Weights.Representation.Main
import Motives.AbelianVarieties.Weights.NumberField.SumOverPlaces
import Motives.AbelianVarieties.Weights.LFunction.Main
import Motives.AbelianVarieties.Weights.SatoTate.Main
import Motives.AbelianVarieties.Weights.Variety.Main

namespace Weights
variable (ℓ ℓ' : ℕ) [Fact ℓ.Prime] [Fact ℓ'.Prime]

theorem mostPrimesBoundEveryPrime_five : Statement.MostPrimesBoundEveryPrime ℓ 5 :=
  AbelianMotives.ModelBaseHypothesis.mostPrimesBoundEveryPrime_holds ℓ 5

theorem firstWeightTheoremNumberField_five : Statement.MostPrimesBoundEveryPrimeNumberField ℓ 5 :=
  AbelianMotives.ModelBaseHypothesis.firstWeightTheoremNumberField_of_prime ℓ 5

theorem square_root_cancellation_weights : Statement.TheoremB ℓ := AbelianMotives.ModelBaseHypothesis.square_root_cancellation ℓ

theorem theoremC : Statement.PurityOfConstituents ℓ 5 := Purity.theoremC (mostPrimesBoundEveryPrime_five ℓ) (square_root_cancellation_weights ℓ)

theorem secondWeightTheoremNumberField_five : Statement.PurityOfConstituentsNumberField ℓ 5 := Purity.secondWeightTheoremNumberField_of_secondWeightTheorem (theoremC ℓ)

theorem traceSum : TraceSumTheorem ℓ := AbelianMotives.ModelBaseHypothesis.traceSum ℓ

theorem primeSumTheorem : PrimeSumTheorem ℓ := Field.primeSum_of_traceSum (traceSum ℓ)

theorem weightDecomposition : Purity.WeightDecomposition ℓ :=
  Purity.weightDecomposition (Purity.systemPurity (secondWeightTheoremNumberField_five ℓ))

theorem satoTateTheorem : Statement.SatoTateTheorem ℓ := SatoTate.satoTateTheorem (traceSum ℓ)

theorem cuspFormTheorem : Statement.CuspFormTheorem ℓ :=
  LFunction.cuspFormTheorem (traceSum ℓ) (primeSumTheorem ℓ) (weightDecomposition ℓ)

end Weights
