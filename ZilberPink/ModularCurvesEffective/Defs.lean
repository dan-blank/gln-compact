import Mathlib
import ZilberPink.ModularCurvesEffective.Statement
import ZilberPink.ModularCurves.LocalCount.Statements
import ZilberPink.ModularCurves.AxSchanuel.Statements
import ZilberPink.ModularCurves.GeneralField.ReductionStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective

open Metric Polynomial ZilberPinkModularCurves

noncomputable section

def Big (M : ℕ) : Prop := 65536 ≤ M
def dC (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)
end

end ModularCurvesEffective
