import AbelianVarieties.IsogenyEstimate.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.G

open NumberField Polynomial

noncomputable section

def mvNorm {σ : Type} (f : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ f.support, (f.coeff m).natAbs

def HasDegreeAndNormLe {σ : Type} (f : MvPolynomial σ ℤ) (n : ℕ) : Prop :=
  f.totalDegree ≤ n ∧ mvNorm f ≤ 2 ^ n

def G1i : Prop :=
  ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    (D : Derivation R A A),
    ∃! D' : Derivation R B B, ∀ a : A, D' (algebraMap A B a) = algebraMap A B (D a)

def DerivationExtendsUniquely : Prop :=
  ∀ (R K L : Type) [CommRing R] [Field K] [Field L] [CharZero K] [Algebra R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L] (D : Derivation R K K),
    ∃! D' : Derivation R L L, ∀ a : K, D' (algebraMap K L a) = algebraMap K L (D a)

def IsPrimeVal {κ K : Type} [Field κ] [Field K] [Algebra κ K] (s : K)
    (v : AddValuation K (WithTop ℤ)) (π : K) : Prop :=
  (∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) ∧ 0 ≤ v s ∧ v π = 1

def NormalizedDerivationStatement : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsPrimeVal (κ := κ) s v π →
    ∀ d : Derivation ℤ K K,
      (∀ c : κ, d (algebraMap κ K c) = 0) → d ≠ 0 →
        π / d π * d π = π ∧ ∀ g : K, 0 ≤ v g → 1 ≤ v (π / d π * d g)

def derivSeries {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L]
    (D : Derivation ℤ A A) (α : A →+* L) (b : A) : PowerSeries L :=
  PowerSeries.mk fun j => ((Nat.factorial j : ℚ)⁻¹) • α ((⇑D)^[j] b)

def G3i : Prop :=
  ∀ (A L : Type) [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A) (α : A →+* L),
    (∃ Φ : A →+* PowerSeries L, ∀ b, Φ b = derivSeries D α b) ∧
      ∀ b, PowerSeries.derivative (derivSeries D α b) = derivSeries D α (D b)

def RingHomEqTaylorSeries : Prop :=
  ∀ (Y L : Type) [CommRing Y] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ Y Y) (S : Set Y),
    Subring.closure S = ⊤ → ∀ Φ : Y →+* PowerSeries L,
      (∀ g ∈ S, PowerSeries.derivative (Φ g) = Φ (D g)) →
        ∀ b, Φ b = derivSeries D ((PowerSeries.constantCoeff (R := L)).comp Φ) b

def TruncatedTaylorRingHom : Prop :=
  ∀ (A O : Type) [CommRing A] [CommRing O] (D : Derivation ℤ A A) (α : A →+* O) (t : O) (T : ℕ),
    IsUnit (Nat.factorial T : O) →
      ∃ ψ : A →+* O ⧸ Ideal.span {t ^ T}, ∀ b : A,
        ψ b = Ideal.Quotient.mk _
          (∑ j ∈ Finset.range T, α ((⇑D)^[j] b) * t ^ j * Ring.inverse (Nat.factorial j : O))

def G4pderiv : Prop :=
  ∀ (σ : Type) (i : σ) (f : MvPolynomial σ ℤ),
    mvNorm (MvPolynomial.pderiv i f) ≤ f.totalDegree * mvNorm f ∧
      (MvPolynomial.pderiv i f).totalDegree ≤ f.totalDegree

def G4subst : Prop :=
  ∀ (σ τ : Type) (f : MvPolynomial σ ℤ) (lam : σ → MvPolynomial τ ℤ),
    (∀ M : ℕ, 1 ≤ M → (∀ i, mvNorm (lam i) ≤ M) →
      mvNorm (MvPolynomial.bind₁ lam f) ≤ mvNorm f * M ^ f.totalDegree) ∧
    ((∀ i, (lam i).totalDegree ≤ 1) → (MvPolynomial.bind₁ lam f).totalDegree ≤ f.totalDegree)

def projectivePointOfAffine {F ι : Type} [Field F] (ξ : ι → F) : Option ι → F :=
  fun o => o.elim 1 ξ

def G7c : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (y : ι → K) (l : K) (k m n : ℕ)
    (c : ℝ), 1 ≤ n → 1 ≤ c →
    (∀ (v : FinitePlace K) (i : ι), v (y i) ≤ max 1 (v l) ^ k * ((v (n : K))⁻¹) ^ m) →
    (∀ (v : InfinitePlace K) (i : ι), v (y i) ≤ c * max 1 (v l) ^ k) →
      Height.logHeight (projectivePointOfAffine y) ≤
        k * Height.logHeight₁ l + Module.finrank ℚ K * (m * Real.log n + Real.log c)

end

end IsogenyEstimate.G
