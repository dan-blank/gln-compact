import ForMathlib.Analysis.WeylIntegration.Proof.Defs

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Real Nat ComplexConjugate
open Science.CliqueDecomposition (LabelPair)

noncomputable section

namespace Science.WeylIntegration

variable {n : ℕ}

instance : SigmaFinite (hermVolume n) :=
  (hermHomeo (n := n)).toMeasurableEquiv.sigmaFinite_map

theorem coe_hermConj (U : unitaryGroup (Fin n) ℂ) (H : Herm n) :
    (hermConj U H : Mat n) = (U : Mat n) * H * star (U : Mat n) := rfl

theorem hermConj_mul (U V : unitaryGroup (Fin n) ℂ) (H : Herm n) :
    hermConj (U * V) H = hermConj U (hermConj V H) := by
  apply Subtype.ext
  simp only [coe_hermConj, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

scoped instance isAddHaarMeasure_volume_coords : (volume : Measure (Coords n)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

end Science.WeylIntegration
