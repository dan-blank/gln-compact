import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.BasicDefinitions

open NumberField Complex

set_option linter.unusedVariables false

namespace PadicSections.G.HilbertQuasimodularForms

noncomputable section

abbrev H (F : Type) [Field F] : Type := ↥(UpperHalfPlaneProduct F)

def HolomorphicFunctionRing (F : Type) [Field F] [NumberField F] : Subring (H F → ℂ) where
  carrier := {f | ∃ g : (T F → ℂ) → ℂ, DifferentiableOn ℂ g (UpperHalfPlaneProduct F) ∧ ∀ z : H F, f z = g z}
  mul_mem' := by
    rintro f₁ f₂ ⟨g₁, h₁, e₁⟩ ⟨g₂, h₂, e₂⟩
    exact ⟨fun x => g₁ x * g₂ x, h₁.mul h₂, fun z => by simp [e₁, e₂]⟩
  one_mem' := ⟨fun _ => 1, differentiableOn_const 1, fun _ => rfl⟩
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, h₁, e₁⟩ ⟨g₂, h₂, e₂⟩
    exact ⟨fun x => g₁ x + g₂ x, h₁.add h₂, fun z => by simp [e₁, e₂]⟩
  zero_mem' := ⟨fun _ => 0, differentiableOn_const 0, fun _ => rfl⟩
  neg_mem' := by
    rintro f ⟨g, h, e⟩
    exact ⟨fun x => -g x, h.neg, fun z => by simp [e]⟩

abbrev HolomorphicFractionField (F : Type) [Field F] [NumberField F] : Type := FractionRing (HolomorphicFunctionRing F)

abbrev P (F : Type) [Field F] [NumberField F] : Type := MvPolynomial (T F) (HolomorphicFractionField F)

def Lift {F : Type} [Field F] [NumberField F] (Φ : MvPolynomial (T F) ((T F → ℂ) → ℂ)) (Ψ : P F) : Prop :=
  ∀ m, ∃ f : HolomorphicFunctionRing F, (∀ z : H F, (f : H F → ℂ) z = Φ.coeff m z) ∧ Ψ.coeff m = algebraMap (HolomorphicFunctionRing F) (HolomorphicFractionField F) f

def jM {F : Type} [Field F] (g : Matrix (Fin 2) (Fin 2) F) (z : T F → ℂ) (τ : T F) : ℂ :=
  ((τ (g 1 0) : ℝ) : ℂ) * z τ + ((τ (g 1 1) : ℝ) : ℂ)

def mobiusMatrixAction {F : Type} [Field F] (g : Matrix (Fin 2) (Fin 2) F) (z : T F → ℂ) : T F → ℂ :=
  fun τ => (((τ (g 0 0) : ℝ) : ℂ) * z τ + ((τ (g 0 1) : ℝ) : ℂ)) / jM g z τ

def HasTotallyPositiveDet {F : Type} [Field F] (g : GL (Fin 2) F) : Prop :=
  ∀ τ : T F, 0 < τ (g : Matrix (Fin 2) (Fin 2) F).det

def ev2 {F : Type} [Field F] (Φ : MvPolynomial (T F) ((T F → ℂ) → ℂ)) (z y : T F → ℂ) : ℂ :=
  MvPolynomial.eval₂ (Pi.evalRingHom (fun _ : T F → ℂ => ℂ) z) y Φ

def IsHilbertModular {F : Type} [Field F] [NumberField F] (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) (W : T F → ℤ)
    (h : (T F → ℂ) → ℂ) : Prop :=
  IsQuasimodular₂ Δ W h (MvPolynomial.C h)

def HasHeckeRecurrence {F : Type} [Field F] [NumberField F] (N : ℕ) (a : 𝓞 F → ℤ) : Prop :=
  HasPolynomialTraceGrowth (fun ν => ((a ν : ℤ) : ℂ)) ∧ (∀ ν, a ν ≠ 0 → (N : 𝓞 F) ∣ ν - 1) ∧
    ∃ (ϖ : 𝓞 F) (t n : ℤ), Pos ϖ ∧ ¬ IsUnit ϖ ∧ n ≠ 0 ∧
      ∀ ν : 𝓞 F, a (ν * ϖ ^ 2) + n * a ν = t * a (ν * ϖ)

def HasAdicSeriesApproximation {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ) (N : ℕ)
    (a : 𝓞 F → ℤ) : Prop :=
  ∃ (C : ℝ) (c : ℕ), ∀ k : ℕ, ∃ (d : ℕ) (A : 𝓞 F → Ω),
    (d : ℝ) ≤ C * ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) ^ c ∧
      BoundedQuasimodularSeries Ω abv N (fun _ => ((2 + 2 * d : ℕ) : ℤ)) A ∧
      ∀ ν : 𝓞 F, (A ν ≠ 0 → (4 : 𝓞 F) ∣ ν - 1) ∧
        abv (((a ν * IntegerNormOfAlgebraicInteger ν ^ d : ℤ) : Ω) - A ν) ≤ abv 2 ^ k

def PolynomialTransformationLawAt {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) (N : ℕ) : Prop :=
  ∀ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F), IsFiniteIndexInModularGroup Δ →
    ∀ (W : T F → ℤ) (h : (T F → ℂ) → ℂ) (Φ : MvPolynomial (T F) ((T F → ℂ) → ℂ)), IsQuasimodular₂ Δ W h Φ →
      (∀ γ ∈ Δ, ∀ z w : H F, (w : T F → ℂ) = moebiusActionAtEmbeddings γ z → ∀ y : T F → ℂ,
          ev2 Φ w (fun τ => j γ z τ ^ 2 * y τ) = AutomorphyFactorProduct γ z W * ev2 Φ z (y + yy γ z)) ∧
        ∀ m : T F →₀ ℕ, ((∃ z : H F, Φ.coeff m z ≠ 0) ∧
            ∀ m' : T F →₀ ℕ, m ≤ m' → (∃ z : H F, Φ.coeff m' z ≠ 0) → m' = m) →
          IsHilbertModular Δ (fun τ => W τ - 2 * ((m τ : ℕ) : ℤ)) (Φ.coeff m)

def Q2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → ∀ N : ℕ, N ≠ 0 → PolynomialTransformationLawAt Ω abv hΩ N

end

end PadicSections.G.HilbertQuasimodularForms
