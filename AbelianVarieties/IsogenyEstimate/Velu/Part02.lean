import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.V.RatFuncDerivDenominator

open Polynomial IsogenyEstimate

noncomputable section

variable {Om : Type} [Field Om]

local notation "φ" => algebraMap Om[X] (RatFunc Om)

end

end IsogenyEstimate.V.RatFuncDerivDenominator
