import Mathlib
import ZilberPink.ModularCurves.Statement
import ZilberPink.ModularCurves.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.H

open Metric Finset

noncomputable section

def intMonomial (x : Fin 8 → ℤ) (β : Fin 8 → ℕ) : ℂ := ∏ j, ((x j : ℂ)) ^ (β j)

def mono {n : ℕ} (τ : ℂ → Fin n → ℂ) (x : ℂ → Fin 8 → ℤ) (β : Fin 8 → ℕ) (a : Fin n → ℕ)
    (u : ℂ) : ℂ :=
  intMonomial (x u) β * ∏ k, τ u k ^ a k

def matrixAtSlot (s : Fin 2) (x : Fin 8 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun a b => x ⟨4 * s.val + 2 * a.val + b.val, by
    have := s.isLt; have := a.isLt; have := b.isLt; omega⟩

example (x : Fin 8 → ℤ) : matrixAtSlot 1 x 1 0 = x 6 := rfl

end

end ZilberPinkModularCurves.H
