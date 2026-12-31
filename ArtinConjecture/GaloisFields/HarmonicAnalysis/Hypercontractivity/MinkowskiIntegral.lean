import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.FourthMomentBound

lemma integrable_of_measurable_abs_le {α : Type*} [MeasurableSpace α] (m : Measure α) [IsFiniteMeasure m] {f : α → ℝ}
    (hf : Measurable f) (M : ℝ) (hM : ∀ a, |f a| ≤ M) : Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall fun a => by
    rw [Real.norm_eq_abs]; exact hM a)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

end ArtinGaloisProofs.FourthMomentBound
