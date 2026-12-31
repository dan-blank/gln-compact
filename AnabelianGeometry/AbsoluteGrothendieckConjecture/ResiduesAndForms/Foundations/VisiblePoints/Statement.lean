import AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveResiduesStatements

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

abbrev pointFunctionField (K : Type) [Field K] (HH : Type) [Field HH] [Algebra K HH] {n : ℕ}
    (v : Fin n → HH) : IntermediateField K HH :=
  IntermediateField.adjoin K (Set.range v)

def coordinateGenerator (K : Type) [Field K] (HH : Type) [Field HH] [Algebra K HH] {n : ℕ}
    (v : Fin n → HH) (j : Fin n) : pointFunctionField K HH v :=
  ⟨v j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩

def coordinatePairing (K : Type) [Field K] (HH : Type) [Field HH] [Algebra K HH] {n : ℕ}
    (v : Fin n → HH) (w : Fin n → K) : pointFunctionField K HH v :=
  ∑ j, algebraMap K (pointFunctionField K HH v) (w j) * coordinateGenerator K HH v j

def isPullbackCoeff (K : Type) [Field K] (HH : Type) [Field HH] [Algebra K HH] {n : ℕ}
    (v : Fin n → HH) (δ : Derivation ℤ HH HH)
    (ℓ : KaehlerDifferential K (pointFunctionField K HH v) →ₗ[pointFunctionField K HH v] HH) : Prop :=
  ∀ f : pointFunctionField K HH v, ℓ (KaehlerDifferential.D K (pointFunctionField K HH v) f) = δ (f : HH)

def areProportional {HH : Type} [Field HH] {n : ℕ} (a b : Fin n → HH) : Prop :=
  ∃ c : HH, c ≠ 0 ∧ ∀ j, a j = c * b j

def isHomogeneousMvIdeal {K : Type} [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∀ P ∈ p, ∀ m : ℕ, homogeneousComponent m P ∈ p

def linearSubstitutionAut : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (g : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hg : ∀ j l, ‖g j l - if j = l then 1 else 0‖ < 1),
    ∃ φ : GaussCompletion K d ≃+* GaussCompletion K d, Continuous φ ∧ (∀ f, ‖φ f‖ = ‖f‖) ∧
      (∀ c, φ (gaussCompletionConst K d c) = gaussCompletionConst K d c) ∧
      (∀ j, φ (gaussCompletionVar K d j) = ∑ l, gaussCompletionConst K d (g j l) * gaussCompletionVar K d l) ∧
      ∀ l f, gaussCompletionPderiv K d l (φ f) = φ (∑ j, gaussCompletionConst K d (g j l) * gaussCompletionPderiv K d j f)

def formCoeffData (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    {I : Type} [Fintype I] (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH)
    (yv : I → Fin (d + 1) → HH) (ρ : I → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) : Prop :=
  (∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d j f)) ∧
  (∀ i, (∀ j k, E i j k = 0) ∨
      (ρ i ≠ 0 ∧ (∀ j k, E i j k = ρ i * yv i j * yv i k) ∧ (∀ j, yv i j ≠ 0) ∧
        ∑ j, extensionVar K d HH j * yv i j = 0 ∧
        (∀ j k l, D' l (E i j k) = D' k (E i j l)) ∧
        (∀ j k l, D' l (yv i j / yv i 0) * yv i k = D' k (yv i j / yv i 0) * yv i l))) ∧
  (∀ σ : HH ≃ₐ[GaussCompletion K d] HH, ∃ π : Equiv.Perm I,
      ∀ i, m (π i) = m i ∧ ∀ j k, σ (E i j k) = E (π i) j k) ∧
  (∀ c j, x c j ≠ 0) ∧
  (∀ j k, ∑ i, extensionConstHom K d HH (m i) * E i j k = algebraMap _ HH
      (∑ c, gaussCompletionConst K d (x c j * x c k) / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l))

def rawFormCoeffData (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    {I : Type} [Fintype I] (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH)
    (yv : I → Fin (d + 1) → HH) (ρ : I → HH) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin (d + 1) → K) : Prop :=
  (∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K d j f)) ∧
  (∀ i, (∀ j k, E i j k = 0) ∨
      (ρ i ≠ 0 ∧ (∀ j k, E i j k = ρ i * yv i j * yv i k) ∧ yv i ≠ 0 ∧
        ∑ j, extensionVar K d HH j * yv i j = 0 ∧
        (∀ j k l, D' l (E i j k) = D' k (E i j l)) ∧
        (∀ j k l n, yv i n ≠ 0 →
          D' l (yv i j / yv i n) * yv i k = D' k (yv i j / yv i n) * yv i l))) ∧
  (∀ σ : HH ≃ₐ[GaussCompletion K d] HH, ∃ π : Equiv.Perm I,
      ∀ i, m (π i) = m i ∧ ∀ j k, σ (E i j k) = E (π i) j k) ∧
  (∀ c, x c ≠ 0) ∧
  (∀ j k, ∑ i, extensionConstHom K d HH (m i) * E i j k = algebraMap _ HH
      (∑ c, gaussCompletionConst K d (x c j * x c k) / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l))

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
