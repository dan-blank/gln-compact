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

end

end ZilberPinkModularCurves
