import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.V

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Objects

variable {Om : Type*} [Field Om] [DecidableEq Om]

def yc {W : WeierstrassCurve.Affine Om} : W.Point → Om
  | .zero => 0
  | .some _ y _ => y

variable (l : Om) (C : AddSubgroup (Leg l).toAffine.Point)

def VeluX₂ : RatFunc Om :=
  RatFunc.X + ∑ᶠ T ∈ Cstar l C,
    (algebraMap Om (RatFunc Om) ((derivative (f l)).eval (xc T)) /
        (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) +
      2 * algebraMap Om (RatFunc Om) ((f l).eval (xc T)) /
        (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) ^ 2)

def gam : Om := l * ∏ᶠ T ∈ Cstar l C, l / xc T ^ 2

def oneVelu : Fin 6 → Om := ![1, l, a l, P l C, Q l C, R l C]

abbrev bc (L : Type*) [Field L] [Algebra Om L] [DecidableEq L] :
    (Leg l).toAffine.Point →+ ((Leg l).toAffine⁄L).Point :=
  Point.baseChange (W' := (Leg l).toAffine) Om L

end Objects

def V1b : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra Om L] [DecidableEq L] (S : ((Leg l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ bc l L T) →
        RatFunc.eval (algebraMap Om L) (xc S) (VeluX₂ l C) =
          xc S + ∑ᶠ T ∈ Cstar l C, (xc (S + bc l L T) - algebraMap Om L (xc T))

def V1c : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra Om L] [DecidableEq L] (S : ((Leg l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ bc l L T) →
        yc S * RatFunc.eval (algebraMap Om L) (xc S) (ratFuncDeriv (VeluX₂ l C)) =
          ∑ᶠ T ∈ (C : Set (Leg l).toAffine.Point), yc (S + bc l L T)

def V1d : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra Om L] [DecidableEq L] (S : ((Leg l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ bc l L T) → ∀ U ∈ C,
        RatFunc.eval (algebraMap Om L) (xc (S + bc l L U)) (VeluX₂ l C) =
            RatFunc.eval (algebraMap Om L) (xc S) (VeluX₂ l C) ∧
          yc (S + bc l L U) *
              RatFunc.eval (algebraMap Om L) (xc (S + bc l L U)) (ratFuncDeriv (VeluX₂ l C)) =
            yc S * RatFunc.eval (algebraMap Om L) (xc S) (ratFuncDeriv (VeluX₂ l C))

def V2a : Prop :=
  ∀ (Om : Type) [Field Om] [CharZero Om] [DecidableEq Om] (l : Om), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C],
      algebraMap Om[X] (RatFunc Om) (f l) * ratFuncDeriv (VeluX₂ l C) ^ 2 = aeval (VeluX₂ l C) (g l C)

def V6a : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (Leg l).toAffine.Point) [Finite C],
      Height.logHeight (oneVelu l C) / (Module.finrank ℚ F : ℝ) ≤
        5 * hgt l + 25 * Real.log (6 * (ord l C : ℝ))

end

end IsogenyEstimate.V
