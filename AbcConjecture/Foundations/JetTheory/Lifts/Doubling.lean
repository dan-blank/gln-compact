module

public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages
import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Depth

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

def Sc.kk (s : Sc) (κ : ℕ) : ℕ := ⌈s.t ^ κ⌉₊

variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ} (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
end AbcFoundations.JetTheory
