import AbelianVarieties.IsogenyEstimate.Velu.RationalFunctionValues

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.V.VeluQuotientEquation

open Polynomial

noncomputable section

section Alg

variable {Om : Type} [Field Om]

local notation "alg" => algebraMap Om[X] (RatFunc Om)

end Alg

section Isog

variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om]

local notation "alg" => algebraMap Om[X] (RatFunc Om)
local notation "algc" => algebraMap Om (RatFunc Om)

variable (l : Om) (C : AddSubgroup (IsogenyEstimate.Leg l).toAffine.Point) [Finite C]

end Isog


section Val

variable {Om : Type} [Field Om] {L : Type} [Field L] [Algebra Om L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap Om L

end Val

section Est

variable {Om : Type} [Field Om] {L : Type} [Field L] [Algebra Om L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap Om L

end Est

section Est2

variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om] {L : Type} [Field L] [Algebra Om L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap Om L

variable (l : Om) (C : AddSubgroup (IsogenyEstimate.Leg l).toAffine.Point) [Finite C]

end Est2


end

end IsogenyEstimate.V.VeluQuotientEquation
