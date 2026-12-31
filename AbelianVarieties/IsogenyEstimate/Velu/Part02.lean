import AbelianVarieties.IsogenyEstimate.Statement


namespace IsogenyEstimate.V.RatFuncDerivDenominator

open Polynomial IsogenyEstimate

noncomputable section

variable {Om : Type} [Field Om]

local notation "φ" => algebraMap Om[X] (RatFunc Om)

end

end IsogenyEstimate.V.RatFuncDerivDenominator
