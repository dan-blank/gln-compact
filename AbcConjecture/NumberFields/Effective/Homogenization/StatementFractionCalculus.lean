import AbcConjecture.NumberFields.Plan.Part01
import AbcConjecture.NumberFields.Calculus.StepStatements

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations MvPolynomial BlockC

def TemplateWeightLeOne : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : Idx ι φ s k), 1 ≤ k →
  ∀ l, (indexedTemplate ι κ φ n s k x).τ l ≤ 1

end AbcNumberFields.E.Homog
