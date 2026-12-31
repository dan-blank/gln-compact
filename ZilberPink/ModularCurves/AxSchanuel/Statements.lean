import Mathlib
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.LocalBranches.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I

open Metric
open scoped MatrixGroups

noncomputable section

structure Setup (n : ℕ) where
  C : Curve n
  α0 : Piece n
  S0 : Finset (Fin n)
  hover : Over α0 C
  S0_ne : S0.Nonempty
  S0_sub : S0 ⊆ C.S

def vecPoly {σ : Type} (p : Fin 3 → ℚ) (k : σ) : MvPolynomial σ ℂ :=
  MvPolynomial.C (p 0 : ℂ) + MvPolynomial.C (p 1 : ℂ) * MvPolynomial.X k +
    MvPolynomial.C (p 2 : ℂ) * MvPolynomial.X k ^ 2

def der {σ : Type} (ξ : σ → Fin 3 → ℚ) :
    Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) :=
  MvPolynomial.mkDerivation ℂ fun k => vecPoly (ξ k) k

def Iα {n : ℕ} (α0 : Piece n) (S0 : Finset (Fin n)) : Set (MvPolynomial S0 ℂ) :=
  {Q | ∀ u ∈ UpperHalfPlaneSet₅, MvPolynomial.eval (fun k : S0 => α0.β u k) Q = 0}

def gLie {n : ℕ} (α0 : Piece n) (S0 : Finset (Fin n)) : Set (S0 → Fin 3 → ℚ) :=
  {ξ | ∀ Q ∈ Iα α0 S0, der ξ Q ∈ Iα α0 S0}

def ProjectionSurjective {n : ℕ} (X : Setup n) : Prop :=
  ∀ (i : Fin n) (hi : i ∈ X.S0) (p : Fin 3 → ℚ), ∃ ξ ∈ gLie X.α0 X.S0, ξ ⟨i, hi⟩ = p

end

end ZilberPinkModularCurves.I
