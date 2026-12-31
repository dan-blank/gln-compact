import AbcConjecture.NumberFields.DegreeFreeVojta.LargeDiscriminantProductFormula
import AbcConjecture.NumberFields.Vojta.Charts.Statement
import AbcConjecture.NumberFields.UniformHeightBounds.Stages
import AbcConjecture.NumberFields.Vojta.GaussMap.Statement

noncomputable section
namespace AbcNumberFields.Free
open AbcFoundations MvPolynomial NumberField Height Module AbcVojtaHyperbolicity V V.Types
open AbcNumberFields.SharpDiscriminant.Core (Model)

def UniformiserInField : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ),
  finrank ℚ F = d → 0 < A → (Function.support n).Finite →
  (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ ht (u : F) ≤ C * (1 + ∑ᶠ w, n w + Real.log |(discr F : ℝ)|) ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
def UniformiserInFieldOf : Prop := Approximation → FiniteValues → UniformiserInField

end AbcNumberFields.Free
