module
public import AbcConjecture.NumberFields.Vojta.Effective.Size.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Size
open MvPolynomial

def ModByMonicBound : Prop := ∀ (σ : Type) (g k : ℕ) (W : Polynomial (MvPolynomial σ ℤ)), W.Monic →
  (∀ i, Bounded g (W.coeff i)) → ∀ j, Bounded ((g + 1) * k) ((Polynomial.X ^ k %ₘ W).coeff j)

end AbcNumberFields.V.EffectiveHeightInequalities.Size
