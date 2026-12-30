module
public import AbcConjecture.NumberFields.SuperellipticCurves.ExplicitBounds.Family.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.CurveCount.SuperellipticExplicitBounds.Family

open MvPolynomial NumberField Height Module AbcNumberFields.CurveCount AbcNumberFields.V.EffectiveHeightInequalities

def SystemSize : Prop :=
  ∀ (k n s g : ℕ) (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, Bounded s (E b)) → s ≤ g → 2 ≤ g →
      Fintype.card (Coord k n T) ≤ (k + 3) * (n + 2) ∧ ∀ i, Bounded g (systemEq (n := n) T E i)

end AbcNumberFields.CurveCount.SuperellipticExplicitBounds.Family
