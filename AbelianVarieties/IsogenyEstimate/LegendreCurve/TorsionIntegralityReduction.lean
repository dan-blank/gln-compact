import AbelianVarieties.IsogenyEstimate.LegendreCurve.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.C.TorsionIntegralityAndRelations
open Polynomial WeierstrassCurve.Affine

section Val

variable {Om : Type} [Field Om] (O : ValuationSubring Om)

theorem pow_le {a : Om} (ha : O.valuation a ≤ 1) (k : ℕ) : O.valuation (a ^ k) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' ha k

end Val

end IsogenyEstimate.C.TorsionIntegralityAndRelations
