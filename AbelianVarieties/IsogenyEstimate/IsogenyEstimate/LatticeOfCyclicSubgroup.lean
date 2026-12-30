import AbelianVarieties.IsogenyEstimate.IsogenyEstimateStatement
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LatticeOfPoint
import AbelianVarieties.IsogenyEstimate.Assembly.VeluMap
import AbelianVarieties.IsogenyEstimate.Assembly.TorsionGaloisInvarianceOfAdditivity
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Frame
import AbelianVarieties.IsogenyEstimate.LegendreCurve.FieldMapOnPoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.LegendreLatticeField

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.F IsogenyEstimate.F.DivisionPolyDescent

noncomputable section

section LegFrame

variable {K : Type} [Field K] [CharZero K]

local notation "Kb" => AlgebraicClosure K

end LegFrame

section Main

variable {K : Type} [Field K] [NumberField K]

local notation "Kb" => AlgebraicClosure K

end Main

end

end IsogenyEstimate.TranscendenceArgument.LegendreLatticeField
