import AbelianVarieties.IsogenyEstimate.Assembly.Statements

namespace IsogenyEstimate.F.DivisionPolyDescent

open Polynomial WeierstrassCurve.Affine

noncomputable section


variable {K : Type} [Field K] [CharZero K]

local notation "Kb" => AlgebraicClosure K

variable {W : WeierstrassCurve K}

end

end IsogenyEstimate.F.DivisionPolyDescent
