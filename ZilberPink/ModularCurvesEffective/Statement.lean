import Mathlib
import ZilberPink.ModularCurves.Statement
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.GeneralField.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective

open UpperHalfPlane ZilberPinkModularCurves

noncomputable section

def exponentialTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ exponentialTower k x

theorem tw_succ (k x : ℕ) : exponentialTower (k + 1) x = 2 ^ exponentialTower k x := rfl
end

end ModularCurvesEffective
