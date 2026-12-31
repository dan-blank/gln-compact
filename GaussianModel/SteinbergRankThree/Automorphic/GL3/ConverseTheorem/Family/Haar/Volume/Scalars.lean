import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.General

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {H S : Set (G k n)} {a : G k n}

namespace Volume

theorem coe_realUnit (x : ℝ) : (realUnit k x 1).1 = ((Real.exp x : ℂ), 1) :=
  Prod.ext rfl (show algebraMap k _ ((1 : ℚ) : k) = 1 by simp)

theorem realUnit_add (x y : ℝ) : realUnit k (x + y) 1 = realUnit k x 1 * realUnit k y 1 :=
  Units.ext (by simp [coe_realUnit, Real.exp_add])

theorem realUnit_zero : realUnit k 0 1 = 1 := Units.ext (by simp [coe_realUnit])

theorem realUnit_neg (x : ℝ) : realUnit k (-x) 1 = (realUnit k x 1)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← realUnit_add, neg_add_cancel, realUnit_zero])

theorem continuous_realUnit : Continuous fun x => realUnit k x 1 := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩ <;> simp only [Function.comp_def, ← realUnit_neg, coe_realUnit] <;> fun_prop

variable (k n) in
def scalar (x : ℝ) : G k n := torus fun _ => realUnit k x 1

theorem scalar_comm (x : ℝ) (g : G k n) : scalar k n x * g = g * scalar k n x := commute_torus_const _ g

def logDet (g : G k n) : ℝ := Real.log (absDet g)

theorem logDet_mul (a b : G k n) : logDet (a * b) = logDet a + logDet b := by
  simp only [logDet, absDet_mul, Real.log_mul (absDet_pos a).ne' (absDet_pos b).ne']

variable [IsImaginaryQuadratic k]

theorem logDet_scalar (x : ℝ) : logDet (scalar k n x) = 2 * n * x := by
  rw [logDet, scalar, absDet_realUnit (fun _ => x) (fun _ => 1)]
  simp; ring

end Volume
open Volume

variable [IsImaginaryQuadratic k]

end AutomorphicGLn.Family
