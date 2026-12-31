import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import ZilberPink.ModularCurves.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular

noncomputable section

def transcendenceDimension {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℕ :=
  (Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q)).toNat

def LiesInSpecialDimLe {n : ℕ} (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, ZilberPinkModularCurves.IsCMValue c ∧ ∀ x ∈ Y, x i = c) ∨
      ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, ZilberPinkModularCurves.ModRel N (x a) (x i)

def modularJComplex (z : ℂ) : ℂ := if h : 0 < z.im then ZilberPinkModularCurves.modularJ ⟨z, h⟩ else 0

def modularJTuple {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun i => modularJComplex (z i)

def ZeroSet {n : ℕ} (Gs : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {y | ∀ F ∈ Gs, MvPolynomial.eval y F = 0}

def rk (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (s : Set F) : ℕ∞ :=
  (AlgebraicIndependent.matroid C F).eRk s

def jInvariantOfEisenstein {ι F : Type} [Field F] (Q R : ι → F) (i : ι) : F :=
  1728 * Q i ^ 3 / (Q i ^ 3 - R i ^ 2)

end

end ZilberPinkModular
