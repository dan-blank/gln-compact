import Mathlib
import ZilberPink.ModularCurves.GeneralField.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C.TorsionIntegralityAndRelations

open Polynomial

noncomputable section

variable {r : ℕ}

instance isAlgebraic_ratAlgebraicClosure : Algebra.IsAlgebraic ℚ Qb := algebraicClosure.isAlgebraic ℚ ℂ

end

end ZilberPinkModularCurves.C.TorsionIntegralityAndRelations
