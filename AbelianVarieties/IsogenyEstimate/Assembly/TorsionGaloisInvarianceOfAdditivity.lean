import AbelianVarieties.IsogenyEstimate.Assembly.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F.DivisionPolyDescent

open Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [CharZero K]

local notation "Kb" => AlgebraicClosure K

variable {W : WeierstrassCurve K}

end

end IsogenyEstimate.F.DivisionPolyDescent
