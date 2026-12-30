import AbelianVarieties.IsogenyEstimate.Velu.Statements
import AbelianVarieties.IsogenyEstimate.Assembly.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.C

open Polynomial WeierstrassCurve.Affine

noncomputable section

def C1a : Prop :=
  ∀ (Om Om' : Type) [Field Om] [Field Om'] [CharZero Om] [DecidableEq Om] [DecidableEq Om']
    (φ : Om →+* Om') (l : Om),
    ∃ m : (Leg l).toAffine.Point →+ (Leg (φ l)).toAffine.Point, Function.Injective m ∧
      ∀ (x y : Om) (h : (Leg l).toAffine.Nonsingular x y),
        ∃ h' : (Leg (φ l)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h'

def LegendreHomogeneousAdditionFormula : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ S T : (Leg l).toAffine.Point, S ≠ 0 → T ≠ 0 → xc S * xc T ≠ l →
      (S + T ≠ 0 → xc (S + T) ≠ 0) ∧ (S - T ≠ 0 → xc (S - T) ≠ 0) ∧
        Polynomial.C ((xc S * xc T - l) ^ 2) * (X - Polynomial.C (xc (S + T))⁻¹) *
            (X - Polynomial.C (xc (S - T))⁻¹) =
          Polynomial.C ((xc S * xc T - l) ^ 2) * X ^ 2 -
            Polynomial.C (2 * (xc S + xc T) * (xc S * xc T + l) + 4 * a2 l * xc S * xc T) * X +
            Polynomial.C ((xc S - xc T) ^ 2)

def TorsionAbscissaValuationBound : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation Om Γ₀) (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (T : (Leg l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (xc T) * v (n : Om) ^ 2 ≤ max 1 (v l)

def LegendreTorsionComplexBound : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (Leg l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖xc T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

end

end IsogenyEstimate.C
