module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas
open MvPolynomial IntermediateField

def SmallCalculus : Prop :=
  ∀ (σ : Type) (X a b : ℕ) (P P' : MvPolynomial σ ℤ), 2 ≤ X →
    (Small X a P → a ≤ b → Small X b P) ∧ (Small X b P → Small X b (-P)) ∧
    (Small X a P → Small X b P' → Small X (max a b + 1) (P + P')) ∧
    (Small X a P → Small X b P' → Small X (a + b) (P * P')) ∧
    (∀ i, Small X b P → Small X (2 * b) (pderiv i P)) ∧
    ∀ (τ : Type) (Q : σ → MvPolynomial τ ℤ), Small X a P → (∀ i, Small X b (Q i)) → Small X (a + a * b) (aeval Q P)

def ChainRule : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (D : Derivation ℤ R R) (v : ι → R) (P : MvPolynomial ι ℤ),
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o)

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas
