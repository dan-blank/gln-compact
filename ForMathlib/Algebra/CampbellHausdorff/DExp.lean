module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import ForMathlib.Calculus.ExpConjugation

@[expose] public section

open scoped Nat
open NormedSpace

namespace Science.CampbellHausdorff

variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]

theorem exp_mul_exp_neg (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 A] (x : A) :
    exp x * exp (-x) = 1 :=
  let _ : NormedAlgebra ℝ A := .restrictScalars ℝ 𝕜 A
  CharacterRegularity.exp_mul_exp_neg_eq_one x

theorem exp_neg_mul_exp (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 A] (x : A) :
    exp (-x) * exp x = 1 := by
  simpa using exp_mul_exp_neg 𝕜 (-x)

end Science.CampbellHausdorff
