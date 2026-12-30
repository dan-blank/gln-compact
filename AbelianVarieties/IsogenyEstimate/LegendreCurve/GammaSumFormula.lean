import AbelianVarieties.IsogenyEstimate.LegendreCurve.AdditionFormulas
import AbelianVarieties.IsogenyEstimate.Velu.RationalFunctionValues

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimate.C.PairConditionAndIsogenyProducts

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.V.VeluTranslates

noncomputable section

variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om]

def d1 (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (T : (Leg l).toAffine.Point) :
    Om[X] :=
  ∏ T' ∈ (cstar_finite l C).toFinset.erase T, (X - Polynomial.C (xc T'))

def d2 (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (T : (Leg l).toAffine.Point) :
    Om[X] :=
  ∏ T' ∈ ((cstar_finite l C).toFinset.erase T).erase (-T), (X - Polynomial.C (xc T'))

end

end IsogenyEstimate.C.PairConditionAndIsogenyProducts
