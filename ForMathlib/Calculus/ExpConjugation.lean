module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.Exponential

public section

namespace Science.CharacterRegularity

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem exp_mul_exp_neg_eq_one (a : A) : NormedSpace.exp a * NormedSpace.exp (-a) = 1 := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ _
  rw [← NormedSpace.exp_add_of_commute (Commute.refl a).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

end Science.CharacterRegularity
