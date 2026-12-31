import Mathlib
import ZilberPink.Modular.Statement
import ZilberPink.ModularCurvesEffective.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective

open ZilberPinkModularCurves ZilberPinkModular ModularCurvesEffective MvPolynomial

noncomputable section

variable {n : ℕ}

def DegSt (K : Set ℂ) (e : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ S : Finset (Fin n), S.card = transcendenceDimension q + 1 →
    ∃ G ∈ q, G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def ex (n : ℕ) : ℕ := exponentialTower 3 (n + 8)

end

end ModularEffective
