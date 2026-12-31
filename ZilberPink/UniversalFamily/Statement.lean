import Mathlib
import ZilberPink.Siegel.Statement

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1
open Matrix Complex SiegelZilberPink
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g n r : ℕ}

def per (τ : Pt g) (v : Fin g ⊕ Fin g → ℝ) : Fin g → ℂ := fromCols (1 : Pt g) (-τ) *ᵥ fun i => (v i : ℂ)
end HypothesesPart1
