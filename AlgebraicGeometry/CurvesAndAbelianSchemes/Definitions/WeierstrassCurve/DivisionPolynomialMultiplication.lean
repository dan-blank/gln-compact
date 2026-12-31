import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.SymmetricAdditionLaw

set_option autoImplicit false

open Polynomial

local macro "eval_simp" : tactic =>
  `(tactic| simp only [eval_C, eval_X, eval_neg, eval_add, eval_sub, eval_mul, eval_pow,
    eval_ofNat, eval_zero, eval_one, evalEval])

universe u

open Polynomial WeierstrassCurve

open Polynomial

open Polynomial

open Polynomial

open Polynomial

open Polynomial
