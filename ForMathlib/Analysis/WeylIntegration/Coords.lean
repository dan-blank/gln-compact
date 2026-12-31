import ForMathlib.Analysis.WeylIntegration.Proof.Defs

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Real Nat ComplexConjugate
open Science.CliqueDecomposition (LabelPair)

noncomputable section

namespace Science.WeylIntegration

variable {n : ℕ}

instance : SigmaFinite (hermVolume n) :=
  (hermHomeo (n := n)).toMeasurableEquiv.sigmaFinite_map

scoped instance isAddHaarMeasure_volume_coords : (volume : Measure (Coords n)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

end Science.WeylIntegration
