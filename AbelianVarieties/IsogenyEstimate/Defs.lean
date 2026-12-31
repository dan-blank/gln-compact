import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Curve

variable {Om : Type*} [Field Om] [CharZero Om] [DecidableEq Om]

def a2 (l : Om) : Om := -(1 + l)

def Leg (l : Om) : WeierstrassCurve Om := { a₁ := 0, a₂ := a2 l, a₃ := 0, a₄ := l, a₆ := 0 }

variable (l : Om) (C : AddSubgroup (Leg l).toAffine.Point)

end Curve

end

end IsogenyEstimate
