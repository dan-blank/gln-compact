import AbelianVarieties.IsogenyEstimate.Velu.RationalFunctionValues
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.UniformisationDescent

open Polynomial WeierstrassCurve.Affine

noncomputable section

example (l : ℂ) (P : (Leg l).toAffine.Point) : ((Leg l).toAffine⁄ℂ).Point := P

end

end IsogenyEstimate.TranscendenceArgument.UniformisationDescent
