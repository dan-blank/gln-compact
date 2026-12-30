import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.LocalTaylorMaps

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount

open MvPowerSeries IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor

noncomputable section

def mon (a b : Fin 4 → ℕ) : Pol := ∏ i, xv i ^ a i * yv i ^ b i

def okw (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) : Prop :=
  (∀ i, i ∉ J → a i = 0 ∧ b i = 0) ∧ ∀ i, 2 * a i + 3 * b i ≤ K

def MonomialFiltration (J : Finset (Fin 4)) (K : ℕ) : Submodule ℂ Pol :=
  Submodule.span ℂ {q | ∃ a b, okw J K a b ∧ q = mon a b}

end

end IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount
