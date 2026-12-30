module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Statements
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.Statement
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Statement
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionField

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

def levelCyclotomicField (M : ℕ) : Subfield ℂ :=
  Subfield.closure {levelRootOfUnity M 1}

def biconeTwist (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ) :
    MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ →ₐ[ℂ]
      MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ :=
  aeval (Sum.elim (fun c => MvPolynomial.C (ε c) * X (Sum.inl (σ c)))
    (fun c => MvPolynomial.C (ε c) * X (Sum.inr (σ c))))

def untwistedConjugate (φ : ℂ ≃+* ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    Characteristic g M ⊕ Characteristic g M → ℂ :=
  Sum.elim (fun c => φ (thetaConstant M τ (σ.symm c)) / ε (σ.symm c))
    (fun c => φ (thetaFunction M τ z (σ.symm c)) / ε (σ.symm c))

def BiconeFourierDescent (g M : ℕ) : Prop :=
  0 < M → ∀ P ∈ thetaBiconeIdeal g M,
    P ∈ Submodule.span ℂ {Q : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ |
      Q ∈ thetaBiconeIdeal g M ∧ ∀ m, Q.coeff m ∈ levelCyclotomicField M}

def CyclotomicBiconeTwist (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (levelRootOfUnity M 1) = levelRootOfUnity M k →
    ∀ σ : Characteristic g M ≃ Characteristic g M, (∀ c, σ c = twistCharacteristic hM k c) →
    ∀ P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ,
      (∀ m, P.coeff m ∈ levelCyclotomicField M) →
      (P ∈ thetaBiconeIdeal g M ↔
        biconeTwist σ (twistScalar M k) (P.map (φ : ℂ →+* ℂ)) ∈ thetaBiconeIdeal g M)

def CyclotomicFieldFacts : Prop :=
  ∀ (g M : ℕ), 0 < M →
    (∀ (ψ : ℂ →+* ℂ) (x : ℂ), x ∈ levelCyclotomicField M → ψ x ∈ levelCyclotomicField M) ∧
      ∀ (k : ℕ) (c : Characteristic g M), twistScalar M k c ∈ levelCyclotomicField M

def ConjugateBiconeZero (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (levelRootOfUnity M 1) = levelRootOfUnity M k →
    ∀ σ : Characteristic g M ≃ Characteristic g M, (∀ c, σ c = twistCharacteristic hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin g → ℂ,
      ∀ P ∈ thetaBiconeIdeal g M, eval (untwistedConjugate φ σ (twistScalar M k) τ z) P = 0

def ConjugateBiconeZeroOf : Prop :=
  CyclotomicFieldFacts → ∀ (g M : ℕ) (hM : 0 < M), BiconeFourierDescent g M →
    CyclotomicBiconeTwist g M hM → ConjugateBiconeZero g M hM

def TwistTransversal : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), 4 ∣ M → Nat.Coprime k M →
    ∀ σ : Characteristic g M ≃ Characteristic g M, (∀ c, σ c = twistCharacteristic hM k c) →
    ∀ T : Finset (Characteristic g M), IsQuarterTransversal M T → IsQuarterTransversal M (T.map σ.toEmbedding)

end AbcNumberFields.ThetaHeights
