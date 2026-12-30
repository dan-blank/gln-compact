module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas
open MvPolynomial IntermediateField

abbrev IntMvPolynomial (s : ℕ) := MvPolynomial (Fin s) ℤ
abbrev IntMvPolynomialFractionRing (s : ℕ) := FractionRing (IntMvPolynomial s)
abbrev ClosureZ (s : ℕ) := AlgebraicClosure (IntMvPolynomialFractionRing s)
abbrev SubfieldZ (s : ℕ) := IntermediateField (IntMvPolynomialFractionRing s) (ClosureZ s)

def coordIn {s : ℕ} (K : SubfieldZ s) (i : Fin s) : K :=
  algebraMap (IntMvPolynomialFractionRing s) K (algebraMap (IntMvPolynomial s) (IntMvPolynomialFractionRing s) (MvPolynomial.X i))

structure Grad {s : ℕ} (K : SubfieldZ s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (coordIn K j) = if i = j then 1 else 0

def Grad.det {s : ℕ} {K : SubfieldZ s} (𝒟 : Grad K) (v : Fin s → K) : K := (Matrix.of fun a i => 𝒟.D i (v a)).det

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
