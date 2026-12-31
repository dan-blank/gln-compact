import AbelianVarieties.IsogenyEstimate.Assembly.Statements


namespace IsogenyEstimate.C.LegendreFrameCoordinates

open IsogenyEstimate IsogenyEstimate.F Polynomial WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

local notation "φ" => algebraMap K (AlgebraicClosure K)

local notation "Kb" => AlgebraicClosure K

end IsogenyEstimate.C.LegendreFrameCoordinates
