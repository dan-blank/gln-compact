import Mathlib

set_option autoImplicit false

open Polynomial

namespace WeierstrassCurve.Affine.Point

universe u

section XCoord

variable {R : Type u} [CommRing R] {W : WeierstrassCurve.Affine R}

def xOrZero : W.Point → R
  | .zero => 0
  | .some x _ _ => x

@[simp] lemma xOrZero_zero : (0 : W.Point).xOrZero = 0 := rfl

@[simp] lemma xOrZero_some {x y : R} (h : W.Nonsingular x y) :
    (Point.some x y h).xOrZero = x := rfl

end XCoord

variable {F : Type u} [Field F] {W : WeierstrassCurve.Affine F}

def ellipticNetTwoZero : W.Point → F
  | .zero => 0
  | .some x y _ => y - W.negY x y

@[simp] lemma ellipticNetTwoZero_zero : (0 : W.Point).ellipticNetTwoZero = 0 := rfl

@[simp] lemma ellipticNetTwoZero_some {x y : F} (h : W.Nonsingular x y) :
    (Point.some x y h).ellipticNetTwoZero = y - W.negY x y := rfl

variable [DecidableEq F]

variable (P Q : W.Point)

variable {P Q}

noncomputable def netCol (A B : W.Point) : ℕ → F
  | 0 => 1
  | 1 => 1
  | m + 2 =>
      netCol A B (m + 1) ^ 2 * (A.xOrZero - ((m + 1) • A + B).xOrZero) / netCol A B m

@[simp] lemma netCol_zero : netCol P Q 0 = 1 := rfl
@[simp] lemma netCol_one : netCol P Q 1 = 1 := rfl

end WeierstrassCurve.Affine.Point
