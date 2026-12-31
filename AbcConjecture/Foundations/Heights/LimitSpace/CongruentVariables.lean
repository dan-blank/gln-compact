module

public import AbcConjecture.Foundations.Heights.LimitSpace.Defs
public import AbcConjecture.Foundations.Heights.LimitSpace.FlatCones

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

open Regime

namespace LimData
variable {R : Regime} (W : LimData R)

def Tower (R : Regime) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

end LimData
end AbcFoundations.Heights
