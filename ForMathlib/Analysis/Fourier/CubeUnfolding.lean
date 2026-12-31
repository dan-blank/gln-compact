import Mathlib

noncomputable section
namespace AnalyticNumberTheory
open BoxIntegral MeasureTheory Complex Set
open scoped Classical

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι]

scoped instance isAddHaarMeasure_volume_pi_prod : (volume : Measure ((ι → ℝ) × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

end AnalyticNumberTheory
