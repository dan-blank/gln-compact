import AbcConjecture.NumberFields.Vojta.Effective.Descent.Statement
import AbcConjecture.NumberFields.Vojta.Effective.FrameInequality.Statement
import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.Statement
import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.PolynomialModels

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
open NumberField Height MvPolynomial Module AbcNumberFields.V
open AbcVojtaHyperbolicity (ht)
open AbcNumberFields.V.EffectiveHeightInequalities (Good jump Lift Jump From Bounded Exceptional AlgOfSize QuotOfSize Specialises Tangent tangentJac
  PairBounded CoverBounded State NextState QuotHeight TangentQuot)
open AbcNumberFields.V.EffectiveHeightInequalities.Field (Sized IsSmallSetOfBoundedSize)
open AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities (DualTo)
open AbcNumberFields.V.Gauss (System)
open Fintype (card)

variable (G : ℕ → ℕ)

def QuotFramesWith : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded g (ρ i)) → (∀ k, Bounded g (p k) ∧ Bounded g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      Tangent ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, tangentJac u v' (a w) ≠ 0) → (∀ w, tangentJac u v' (b w) ≠ 0) →
        frameSum (tangentJac u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          finrank ℚ F * threshold (G g) F

def NormalBoundWith : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.IsLead lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, GaussHyp.Small S.β n (S.ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.Hyp x v → S.NormalAt lead x → S.Exceptional (G n) x ∨
      logHeight (S.plucker v) ≤ S.rhs (1 / (n + 1)) 0 x + finrank ℚ F * threshold (G n) F
end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds

namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
open AbcNumberFields.V
open AbcNumberFields.V.EffectiveHeightInequalities (Good jump Lift Jump NextState QuotHeight TangentQuot)

def baseBound (B : ℕ → ℕ) (k : ℕ) : ℕ := (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), B j
def BaseOf : Prop := ThresholdLaws → ∀ B, CalcOneWith B → Good (baseBound B) ∧ CalcOneWith (baseBound B)
def NormalBoundWithOf : Prop := ThresholdLaws → Gauss.BlocksWithoutFree → ∀ G G', Lift G G' → QuotFramesWith G →
  EffectiveHeightInequalities.FrameVojtaInequalities.PlacesBoundWith G → EffectiveHeightInequalities.FrameVojtaInequalities.Homogenise G → NormalBoundWith G'
def GaussWithOf : Prop := ThresholdLaws → ∀ G G', Lift G G' → NormalBoundWith G → GaussWith G'
end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
