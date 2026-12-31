import AbcConjecture.NumberFields.Vojta.Cover.Statement
import AbcConjecture.NumberFields.Vojta.PlaceClasses.Main
import AbcConjecture.NumberFields.Vojta.PolynomialModel.Statement
import AbcConjecture.NumberFields.Vojta.SmallRelationDescent.Statement
import AbcConjecture.NumberFields.Vojta.Charts.Statement
import AbcConjecture.NumberFields.AllDegrees.BalancedDenominator

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta
open MvPolynomial NumberField Module Height AbcNumberFields.V UniformInequality
open AbcVojtaHyperbolicity (ht)
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcNumberFields.V.Types (Class HasClassForms)
open AbcNumberFields.V.Slow (Frames scale OnFamily FibreDimLT Dominates)

def scaleLoss (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ := (1 + Real.log (finrank ℚ F)) ^ B + logRootDisc F

def Uniformiser : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ lh u ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * fieldError F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A

def ArchimedeanScale : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ), (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * fieldError F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3

def ScaleLossLaws : Prop := ∀ (F : Type) [Field F] [NumberField F], scaleLoss 1 F = fieldError F ∧
  ∀ B : ℕ, 1 ≤ scaleLoss B F ∧ threshold B F = B * scaleLoss B F ∧ ∀ B', B ≤ B' → scaleLoss B F ≤ scaleLoss B' F
def UniformiserOf : Prop := IdealCovering → Uniformiser
def ArchimedeanScaleOf : Prop := BalancedElement → ArchimedeanScale
end AbcNumberFields.DegreeFree.Vojta
