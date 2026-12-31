import Mathlib
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.LocalBranches.Statements


namespace ZilberPinkModularCurves.C

open Polynomial

noncomputable section

instance isAlgClosed_algebraicClosure_rat : IsAlgClosed Qb :=
  (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed

end

end ZilberPinkModularCurves.C
