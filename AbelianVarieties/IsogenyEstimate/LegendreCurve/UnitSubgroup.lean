import AbelianVarieties.IsogenyEstimate.LegendreCurve.ValuationBound
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsogenyEstimate.C.FieldTowerAndLegendreCurveLemmas
open Polynomial WeierstrassCurve.Affine


variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om]

section Count
variable {l : Om} {w : AddValuation Om (WithTop ℤ)}

def val (w : AddValuation Om (WithTop ℤ)) (T : (Leg l).toAffine.Point) : ℤ := WithTop.untopD 0 (w (xc T))

end Count

end IsogenyEstimate.C.FieldTowerAndLegendreCurveLemmas
