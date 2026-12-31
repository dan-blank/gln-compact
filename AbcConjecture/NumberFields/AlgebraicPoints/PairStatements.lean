import AbcConjecture.NumberFields.Vojta.TripleExponential.Fibre
import AbcConjecture.NumberFields.Vojta.TripleExponential.Statement
import AbcConjecture.NumberFields.Chevalley.Statement
import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.Descent
import AbcConjecture.NumberFields.AlgebraicPoints.FrameStatements

noncomputable section
namespace AbcNumberFields.Points
open MvPolynomial NumberField Module Height AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities AbcNumberFields.DegreeFree
open AbcNumberFields.DegreeFree.Vojta
open AbcVojtaHyperbolicity (ht tower)
open Fintype (card)

variable (E : ℕ → ℕ)

def QuotFrames : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded (2 ^ 2 ^ g) (ρ i)) → (∀ k, Bounded g (p k) ∧ Bounded g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      Tangent ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, tangentJac u v' (a w) ≠ 0) → (∀ w, tangentJac u v' (b w) ≠ 0) →
        frameSum (tangentJac u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * threshold (E g) F

def QuotFramesOf : Prop := ScaleLossLaws → ∀ E, FramesWith E → QuotFrames fun g => E ((g + 1) ^ 3) + 1
end AbcNumberFields.Points
