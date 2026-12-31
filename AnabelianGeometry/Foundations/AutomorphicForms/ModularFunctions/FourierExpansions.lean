import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.FiniteIndex

open NumberField Complex

set_option linter.unusedVariables false

namespace PadicSections.G.HilbertQuasimodularForms

noncomputable section

def eF {F : Type} [Field F] [NumberField F] (ν : F) (z : T F → ℂ) : ℂ :=
  cexp (2 * (Real.pi : ℂ) * I * ∑ τ : T F, ((τ ν : ℝ) : ℂ) * z τ)

def IsTotallyPositiveElement {F : Type} [Field F] (ν : F) : Prop := ∀ τ : T F, 0 < τ ν

def L {F : Type} [Field F] [NumberField F] (N : ℕ) : Set F :=
  {ν | (∀ τ : T F, 0 < τ ν) ∧ ∀ x : 𝓞 F, ∃ n : ℤ, Algebra.trace ℚ F ((N : F) * ν * (x : F)) = n}

def sl {F : Type} [Field F] [NumberField F] (ρ : Matrix.SpecialLinearGroup (Fin 2) F) (W : T F → ℤ) (h : (T F → ℂ) → ℂ) :
    (T F → ℂ) → ℂ :=
  fun z => (AutomorphyFactorProduct ρ z W)⁻¹ * h (moebiusActionAtEmbeddings ρ z)

def ph {F : Type} [Field F] [NumberField F] (W : T F → ℤ) (h : (T F → ℂ) → ℂ) (z : T F → ℂ) : ℝ :=
  ‖h z‖ * ∏ τ : T F, (z τ).im ^ ((W τ : ℝ) / 2)

def tr {F : Type} [Field F] [NumberField F] (ν : F) : ℝ := ∑ τ : T F, τ ν

end

end PadicSections.G.HilbertQuasimodularForms
