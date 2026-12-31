import Mathlib
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.LocalBranches.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.J

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

def IsCMIffModularRelSelf : Prop := ∀ x : ℂ, IsCMValue x ↔ ∃ N : ℕ, 2 ≤ N ∧ ModRel N x x

end

end ZilberPinkModularCurves.J
