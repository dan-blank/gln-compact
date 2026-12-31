import Mathlib
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.LocalBranches.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C

open Polynomial

noncomputable section

instance isAlgClosed_algebraicClosure_rat : IsAlgClosed Qb :=
  (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed

end

end ZilberPinkModularCurves.C
