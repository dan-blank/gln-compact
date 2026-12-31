import Mathlib

set_option linter.unusedVariables false

open NumberField Complex

namespace PadicSections.G.HilbertQuasimodularForms

noncomputable section

abbrev T (F : Type) [Field F] : Type := F →+* ℝ

def UpperHalfPlaneProduct (F : Type) [Field F] : Set (T F → ℂ) := {z | ∀ τ, 0 < (z τ).im}

def j {F : Type} [Field F] (γ : Matrix.SpecialLinearGroup (Fin 2) F) (z : T F → ℂ) (τ : T F) : ℂ :=
  ((τ (γ 1 0) : ℝ) : ℂ) * z τ + ((τ (γ 1 1) : ℝ) : ℂ)

def moebiusActionAtEmbeddings {F : Type} [Field F] (γ : Matrix.SpecialLinearGroup (Fin 2) F) (z : T F → ℂ) : T F → ℂ :=
  fun τ => (((τ (γ 0 0) : ℝ) : ℂ) * z τ + ((τ (γ 0 1) : ℝ) : ℂ)) / j γ z τ

def yy {F : Type} [Field F] (γ : Matrix.SpecialLinearGroup (Fin 2) F) (z : T F → ℂ) : T F → ℂ :=
  fun τ => ((τ (γ 1 0) : ℝ) : ℂ) / j γ z τ

def AutomorphyFactorProduct {F : Type} [Field F] [NumberField F] (γ : Matrix.SpecialLinearGroup (Fin 2) F) (z : T F → ℂ)
    (W : T F → ℤ) : ℂ :=
  ∏ τ : T F, j γ z τ ^ W τ

def Γ (F : Type) [Field F] [NumberField F] (N : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F) :=
  ((Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 F)}))).ker).map
    (Matrix.SpecialLinearGroup.map (algebraMap (𝓞 F) F))

def IsFiniteIndexInModularGroup {F : Type} [Field F] [NumberField F] (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) : Prop :=
  Δ ≤ Γ F 1 ∧ Δ.relIndex (Γ F 1) ≠ 0

def Tr {F : Type} [Field F] [NumberField F] (ν : 𝓞 F) : ℤ := Algebra.trace ℤ (𝓞 F) ν

def Pos {F : Type} [Field F] (ν : 𝓞 F) : Prop := ∀ τ : T F, 0 < τ (ν : F)

def ev {F : Type} [Field F] [NumberField F] (A : 𝓞 F → ℂ) (z : T F → ℂ) : ℂ :=
  ∑' ν : 𝓞 F, A ν * cexp (2 * (Real.pi : ℂ) * I * ∑ τ : T F, ((τ (ν : F) : ℝ) : ℂ) * z τ)

def IsQuasimodular₂ {F : Type} [Field F] [NumberField F] (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F))
    (W : T F → ℤ) (h : (T F → ℂ) → ℂ) (Φ : MvPolynomial (T F) ((T F → ℂ) → ℂ)) : Prop :=
  (∀ m, DifferentiableOn ℂ (Φ.coeff m) (UpperHalfPlaneProduct F)) ∧
    ∀ γ ∈ Δ, ∀ z ∈ UpperHalfPlaneProduct F,
      h (moebiusActionAtEmbeddings γ z) = AutomorphyFactorProduct γ z W * MvPolynomial.eval₂ (Pi.evalRingHom (fun _ : T F → ℂ => ℂ) z) (yy γ z) Φ

end

end PadicSections.G.HilbertQuasimodularForms
