module

public import AbcConjecture.Foundations.Heights.LimitSpace.FlatCones

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.AlmostIsometry
open Regime

variable {R : Regime} {τ : Type} [Fintype τ]

theorem negligible_pair_of_family {Z : IntVariableSeq} {V : τ → IntVariableSeq} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i)) (h : R.NearlyIndependent Z V)
    (β : τ) : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => (Z i ω, V β i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map (V β i))) := by
  refine IsNegligible₂.mono h (fun _ => totalVariation_nonneg _ _) fun i => ?_
  have := totalVariation_map_le (UniformNameMeasure.map fun ω => (Z i ω, fun α => V α i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map fun ω α => V α i ω))
    (Prod.map id fun x => x β)
  rwa [Measure.map_map Measurable.of_discrete ((loc_measurable (l i)).prodMk (tuple_measurable (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (tuple_measurable (l' · i))] at this

variable {P : ℕ → ℕ}

end AbcFoundations.Heights.AlmostIsometry
