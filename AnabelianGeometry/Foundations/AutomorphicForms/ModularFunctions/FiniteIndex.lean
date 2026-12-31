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

def jM {F : Type} [Field F] (g : Matrix (Fin 2) (Fin 2) F) (z : T F → ℂ) (τ : T F) : ℂ :=
  ((τ (g 1 0) : ℝ) : ℂ) * z τ + ((τ (g 1 1) : ℝ) : ℂ)

def mobiusMatrixAction {F : Type} [Field F] (g : Matrix (Fin 2) (Fin 2) F) (z : T F → ℂ) : T F → ℂ :=
  fun τ => (((τ (g 0 0) : ℝ) : ℂ) * z τ + ((τ (g 0 1) : ℝ) : ℂ)) / jM g z τ

def IsHilbertModular {F : Type} [Field F] [NumberField F] (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) (W : T F → ℤ)
    (h : (T F → ℂ) → ℂ) : Prop :=
  IsQuasimodular₂ Δ W h (MvPolynomial.C h)

end

end PadicSections.G.HilbertQuasimodularForms
