import AbcConjecture.NumberFields.Effective.Homogenization.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations MvPolynomial

def HShape : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (Tw' ι φ s) ≤ kH k ∧ Fintype.card (Rl' κ φ s) ≤ kH k ∧ Fintype.card φ ≤ kH k ∧ n ≤ kH k ∧ s ≤ kH k ∧
    k < kH k ∧ 1 ≤ k

end AbcNumberFields.E.Homog
