module
public import AbcConjecture.NumberFields.Vojta.Effective.Bound.Lemmas
public import AbcConjecture.NumberFields.Vojta.Effective.FrameInequality.Statement
public import AbcConjecture.NumberFields.Vojta.Effective.ProductFormula.PlaceClasses

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Lang
open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module

variable (G : ℕ → ℕ)

def RootHeight : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), BoundedPoly g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def RootHeightOf : Prop := ∀ G G', Lift G G' → QuotHeight G → RootHeight G'
end AbcNumberFields.V.EffectiveHeightInequalities.Lang
