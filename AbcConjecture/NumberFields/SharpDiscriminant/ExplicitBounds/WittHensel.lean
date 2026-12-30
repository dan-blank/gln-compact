module
public import Mathlib

@[expose] public section

open Polynomial

namespace AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds.Loc

def WittHensel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (g : (WittVector p S)[X]) (a : S),
    (g.map WittVector.constantCoeff).eval a = 0 → IsUnit ((derivative (g.map WittVector.constantCoeff)).eval a) →
    ∃ Θ : WittVector p S, Θ.coeff 0 = a ∧ ∀ j < n, (g.eval Θ).coeff j = 0

end AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds.Loc
