module
public import AbcConjecture.NumberFields.Vojta.Effective.Size.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.Extra.Effective.Size
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Size

def LowestCoeffVanishes : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N] [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

end AbcNumberFields.Extra.Effective.Size
