import Mathlib
import ZilberPink.ModularCurves.GeneralField.Statements


namespace ZilberPinkModularCurves.C.TorsionIntegralityAndRelations

open Polynomial

noncomputable section

variable {r : ℕ}

instance isAlgebraic_ratAlgebraicClosure : Algebra.IsAlgebraic ℚ Qb := algebraicClosure.isAlgebraic ℚ ℂ

end

end ZilberPinkModularCurves.C.TorsionIntegralityAndRelations
