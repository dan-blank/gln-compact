import AbelianVarieties.IsogenyEstimate.Assembly.AuxiliaryStatements
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Frame
import AbelianVarieties.IsogenyEstimate.LegendreCurve.FieldMapOnPoints
import AbelianVarieties.IsogenyEstimate.Assembly.TorsionGaloisInvarianceOfAdditivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F.DescentSymmetricSums

open IsogenyEstimate IsogenyEstimate.F Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K}

local notation "Kb" => AlgebraicClosure K
local notation "φ" => algebraMap K (AlgebraicClosure K)

end

end IsogenyEstimate.F.DescentSymmetricSums
