import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves

open UpperHalfPlane ModularForm

noncomputable section

abbrev Qb : Type := algebraicClosure ℚ ℂ

def modularJ (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

def ModRel (N : ℕ) (x y : ℂ) : Prop :=
  ∃ τ τ' : ℍ, (τ' : ℂ) = (N : ℂ) * (τ : ℂ) ∧ x = modularJ τ ∧ y = modularJ τ'

def IsCMValue (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧ x = modularJ τ

def ZeroLocusPoints {K : Type} [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) : Set (Fin n → K) :=
  {x | ∀ F ∈ p, MvPolynomial.eval x F = 0}

def ComplexZeroSet {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Set (Fin n → ℂ) :=
  {x | ∀ F ∈ p, MvPolynomial.aeval x F = 0}

theorem jInvariant_mul_discriminant (τ : ℍ) : modularJ τ * discriminant τ = E₄ τ ^ 3 := by
  unfold modularJ
  exact div_mul_cancel₀ _ (discriminant_ne_zero τ)

theorem modRel_one (τ : ℍ) : ModRel 1 (modularJ τ) (modularJ τ) :=
  ⟨τ, τ, by simp, rfl, rfl⟩

theorem not_modRel_zero (x y : ℂ) : ¬ ModRel 0 x y := by
  rintro ⟨τ, τ', h, -, -⟩
  have := τ'.im_pos
  have h2 : (τ' : ℂ).im = 0 := by rw [h]; simp
  rw [UpperHalfPlane.coe_im] at h2
  linarith

end

end ZilberPinkModularCurves
