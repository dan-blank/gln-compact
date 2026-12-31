import Mathlib
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.JInvariant.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C

open Polynomial

noncomputable section

instance isAlgClosed_algebraicClosure_rat : IsAlgClosed Qb :=
  (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed

def RationalAdjoinTuple {r : ℕ} (t : Fin r → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range t)

def C1 : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), Transcendental K y →
    ∀ m : ℤ, ∃ σ : ℂ →ₐ[K] ℂ, σ y = y + (m : ℂ)

def G0a : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] [Algebra K ℂ]
    (ι ι' : F →ₐ[K] ℂ), ∃ σ : ℂ →ₐ[K] ℂ, σ.comp ι = ι'

def G0b : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), IsAlgebraic K y →
    (∀ σ : ℂ →ₐ[K] ℂ, σ y = y) → y ∈ Set.range (algebraMap K ℂ)

def G0 : Prop := G0a ∧ G0b

end

end ZilberPinkModularCurves.C
