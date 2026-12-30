module
public import AbcConjecture.NumberFields.Vojta.RationalFunctions.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Vojta.Merge
open AbcNumberFields.V.Rational NumberField Module AbcVojtaHyperbolicity
open AbcNumberFields.UniformInequality (lh lD)

def ProductFormulaLog : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def HeightFacts : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ x : F, ht x⁻¹ = ht x) ∧
  ∀ x : F, x ≠ 0 → ∀ v : InfinitePlace F, |Real.log (v x)| ≤ finrank ℚ F * ht x

end AbcNumberFields.Extra.Vojta.Merge
