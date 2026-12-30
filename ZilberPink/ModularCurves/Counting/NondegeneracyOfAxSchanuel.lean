import Mathlib
import ZilberPink.ModularCurves.Counting.Statements
import ZilberPink.ModularCurves.LocalBranches.Dichotomy
import ZilberPink.ModularCurves.JInvariant.Surjectivity
import ZilberPink.ModularCurves.JInvariant.ModularPolynomial
import ZilberPink.ModularCurves.JInvariant.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.E.GenericState

open Metric

noncomputable section

def lin {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) K :=
  ∑ m ∈ Ψ.support, MvPolynomial.monomial m (ℓ (Ψ.coeff m))

end

end ZilberPinkModularCurves.E.GenericState
