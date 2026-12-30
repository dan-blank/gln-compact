import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.GradedShiftVanishing

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z MvPolynomial

noncomputable section

section Words

variable {l : ℂ} (Λ : Lat l)

def cnt (ws : List (Bool × (Fin 4 → ℂ))) : ℕ := ws.countP (fun x => x.1)

variable (p : Ideal Pol) (V W : Submodule ℂ (Fin 4 → ℂ))

end Words

end

end IsogenyEstimate.TranscendenceArgument.GradedShiftVanishing
