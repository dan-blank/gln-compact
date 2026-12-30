import AbelianVarieties.IsogenyEstimate.Velu.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements
import AbelianVarieties.IsogenyEstimate.Assembly.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightFieldIndependence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

def VeluDataCommutesFieldMap : Prop :=
  ∀ (Om Om' : Type) [Field Om] [Field Om'] [CharZero Om] [CharZero Om'] [DecidableEq Om]
    [DecidableEq Om'] (φ : Om →+* Om') (l : Om)
    (m : (Leg l).toAffine.Point →+ (Leg (φ l)).toAffine.Point),
    (∀ (x y : Om) (h : (Leg l).toAffine.Nonsingular x y),
        ∃ h' : (Leg (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C],
      (ord (φ l) (C.map m) = ord l C ∧ (∀ i, vel (φ l) (C.map m) i = φ (vel l C i)) ∧
        KernelXPolynomial (φ l) (C.map m) = (KernelXPolynomial l C).map φ ∧ V.gam (φ l) (C.map m) = φ (V.gam l C)) ∧
      sx (φ l) (C.map m) = φ (sx l C) ∧ t1 (φ l) (C.map m) = φ (t1 l C) ∧
        t2 (φ l) (C.map m) = φ (t2 l C) ∧ g (φ l) (C.map m) = (g l C).map φ

end

end IsogenyEstimate.F
