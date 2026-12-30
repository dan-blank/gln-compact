module
public import AbcConjecture.NumberFields.Foundations.UniformReduction

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Core
open AbcNumberFields

def CalcEx : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, Calc ι κ φ n s k J₀ Q

end AbcNumberFields.SharpDiscriminant.Core
