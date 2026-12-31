module

public import AbcConjecture.Foundations.Heights.ShearDivision.UniformLaws

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.ShearDivision
open Regime

variable {R : Regime} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem map_comp {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : NameSampleSpace → α}
    (l : Loc Z) (f : α → β) : (UniformNameMeasure.map Z).map f = UniformNameMeasure.map fun ω => f (Z ω) :=
  Measure.map_map Measurable.of_discrete (loc_measurable l)

theorem totalVariation_comp_le {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : NameSampleSpace → α} (l : Loc Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    tv (UniformNameMeasure.map fun ω => f (Z ω)) (p.map f) ≤ tv (UniformNameMeasure.map Z) p := by
  rw [← map_comp l]
  exact totalVariation_map_le _ _ _

theorem totalVariation_pi_unit {Z : NameSampleSpace → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    tv (UniformNameMeasure.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) = tv (UniformNameMeasure.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  refine le_antisymm ?_ ?_
  · have h := totalVariation_comp_le l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rwa [e.symm.map_eq] at h
  · have h := totalVariation_comp_le (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rwa [e.map_eq] at h

end AbcFoundations.Heights.ShearDivision
