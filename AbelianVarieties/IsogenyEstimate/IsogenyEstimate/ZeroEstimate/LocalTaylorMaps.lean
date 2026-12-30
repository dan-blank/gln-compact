import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.TaylorRingHom
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.PowerSeries

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount

open MvPowerSeries IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor

noncomputable section

variable {l : ℂ} (Λ : Lat l) {m : ℕ}

def Phi (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) : Pol →+* MvPowerSeries (Fin m) ℂ :=
  expHom (fun j => Λ.dv (u j)) (MvPolynomial.aeval (Λ.psi w)).toRingHom

end

end IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount
