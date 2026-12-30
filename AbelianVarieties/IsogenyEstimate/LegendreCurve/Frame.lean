import AbelianVarieties.IsogenyEstimate.LegendreCurve.Statements
import AbelianVarieties.IsogenyEstimate.LegendreCurve.PointMapAdditive

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimate.C.LegendreFrameCoordinates

open IsogenyEstimate IsogenyEstimate.F Polynomial WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

local notation "φ" => algebraMap K (AlgebraicClosure K)

local notation "Kb" => AlgebraicClosure K

end IsogenyEstimate.C.LegendreFrameCoordinates
