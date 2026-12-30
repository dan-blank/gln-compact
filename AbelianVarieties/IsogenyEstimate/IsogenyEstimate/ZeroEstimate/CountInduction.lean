import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.DimensionCount

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount

open MvPowerSeries IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor

noncomputable section

variable {l : ℂ} (Λ : Lat l) {m : ℕ}

def good (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
    (N : ℕ) (wt' : Fin m → ℕ) (W : ℕ) (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) : Prop :=
  ∃ q ∈ MonomialFiltration J N, ∀ γ ∈ Γ, t γ - Phi Λ u (p1 + γ) q ∈ WeightedOrderIdeal₂ wt' W

end

end IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount
