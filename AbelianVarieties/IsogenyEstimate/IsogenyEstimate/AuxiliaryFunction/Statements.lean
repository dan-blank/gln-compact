import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.A

open IsogenyEstimate.TranscendenceArgument
open scoped Polynomial

noncomputable section

section Defs

variable {l : ℂ} (Λ : Lat l)

def eta (ℓ : ℕ) : ℝ := ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ)

end Defs

end

end IsogenyEstimate.TranscendenceArgument.A
