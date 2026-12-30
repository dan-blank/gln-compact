module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas
open MvPolynomial IntermediateField

abbrev IntMvPolynomial (s : ℕ) := MvPolynomial (Fin s) ℤ
abbrev IntMvPolynomialFractionRing (s : ℕ) := FractionRing (IntMvPolynomial s)
abbrev ClosureZ (s : ℕ) := AlgebraicClosure (IntMvPolynomialFractionRing s)
abbrev IntMvPolynomialIntegralClosure (s : ℕ) := integralClosure (IntMvPolynomial s) (ClosureZ s)
abbrev SubfieldZ (s : ℕ) := IntermediateField (IntMvPolynomialFractionRing s) (ClosureZ s)

abbrev toInt {s : ℕ} : IntMvPolynomial s →+* IntMvPolynomialIntegralClosure s := algebraMap (IntMvPolynomial s) (IntMvPolynomialIntegralClosure s)

def coordIn {s : ℕ} (K : SubfieldZ s) (i : Fin s) : K :=
  algebraMap (IntMvPolynomialFractionRing s) K (algebraMap (IntMvPolynomial s) (IntMvPolynomialFractionRing s) (MvPolynomial.X i))

def House (X b : ℕ) {s : ℕ} (y : IntMvPolynomialIntegralClosure s) : Prop :=
  ∀ (χ : IntMvPolynomialIntegralClosure s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (toInt (MvPolynomial.X i))‖ ≤ r) → ‖χ y‖ ≤ (X * r) ^ b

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

def HouseCalculus : Prop :=
  ∀ (s X a b : ℕ) (y y' : IntMvPolynomialIntegralClosure s), 2 ≤ X →
    (House X a y → a ≤ b → House X b y) ∧ (House X b y → House X b (-y)) ∧
    (House X a y → House X b y' → House X (max a b + 1) (y + y')) ∧
    (House X a y → House X b y' → House X (a + b) (y * y')) ∧
    (∀ P : IntMvPolynomial s, Small X b P → House X b (toInt P)) ∧
    (∀ (ι : Type) (P : MvPolynomial ι ℤ) (v : ι → IntMvPolynomialIntegralClosure s), Small X a P → (∀ i, House X b (v i)) →
      House X (a + a * b) (aeval v P)) ∧
    ∀ (φ : ClosureZ s ≃ₐ[IntMvPolynomialFractionRing s] ClosureZ s) (hφ : IsIntegral (IntMvPolynomial s) (φ y)), House X b y →
      House X b (⟨φ y, hφ⟩ : IntMvPolynomialIntegralClosure s)

def ChainRule : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (D : Derivation ℤ R R) (v : ι → R) (P : MvPolynomial ι ℤ),
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o)

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas
