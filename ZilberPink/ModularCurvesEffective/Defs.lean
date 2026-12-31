import Mathlib
import ZilberPink.ModularCurvesEffective.Statement
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LatticeOfCyclicSubgroup
import AbelianVarieties.IsogenyEstimate.Assembly.NormalClosureSymmetricSums
import AbelianVarieties.IsogenyEstimate.Velu.Part02
import AbelianVarieties.IsogenyEstimate.Lifting.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective

open Metric Polynomial ZilberPinkModularCurves

noncomputable section

def Big (M : ℕ) : Prop := 65536 ≤ M
end

end ModularCurvesEffective
