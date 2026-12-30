import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Filtration

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount

open MvPowerSeries IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor

noncomputable section

def reducedMonomial (i : Fin 4) (k : ℕ) : Pol :=
  if k % 2 = 0 then xv i ^ (k / 2) else xv i ^ ((k - 3) / 2) * yv i

def red (J : Finset (Fin 4)) (K : ℕ) (n : ↥J → Fin (K + 1)) : Pol := ∏ i : ↥J, reducedMonomial i (n i)

end

end IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount
