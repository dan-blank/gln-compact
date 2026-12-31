import ForMathlib.Operators.QuantumControl.LieAlgebra.Defs
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import ForMathlib.Analysis.WeylIntegration.Coords
import Mathlib.Data.Fintype.EquivFin

open Set NormedSpace Matrix
open Complex (I)

namespace Science.QuantumControl

variable {n : ℕ}

open scoped Matrix.Norms.L2Operator in
theorem mem_lieAlgebraOf_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} :
    X ∈ lieAlgebraOf (unitaryGroup n ℂ) ↔ ∃ K : Matrix _ _ ℂ, K.IsHermitian ∧ X = -I • K := by
  constructor
  · intro h
    have d := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
    have := (d.star.fun_mul d).unique ((hasDerivAt_const 0 1).congr_of_eventuallyEq
      (.of_forall fun t => (h t).1))
    refine ⟨I • X, ?_, by simp [smul_smul]⟩
    rw [IsHermitian, conjTranspose_smul, ← star_eq_conjTranspose,
      show star X = -X by simpa [add_eq_zero_iff_eq_neg] using this]
    simp
  · rintro ⟨K, hK, rfl⟩ t
    let _ : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
    exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t (by
      simp [skewAdjoint.mem_iff, star_eq_conjTranspose, hK.eq]))

end Science.QuantumControl
