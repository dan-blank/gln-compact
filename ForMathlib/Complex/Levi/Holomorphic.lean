import ForMathlib.Complex.Levi.Calculus

open Complex Filter Topology
open scoped ContDiff

namespace SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] {z : E}

theorem leviFormDiag_re {f : E → ℂ} (hf : AnalyticAt ℂ f z) (v : E) :
    leviFormDiag (fun y ↦ (f y).re) z v = 0 := by
  have fderiv_re : fderiv ℝ reCLM = fun _ ↦ reCLM := funext fun _ ↦ reCLM.fderiv
  calc leviFormDiag (fun y ↦ (f y).re) z v
      = leviFormDiag reCLM (f z) (fderiv ℂ f z v) :=
        leviFormDiag_comp_right reCLM.contDiff.contDiffAt hf v
    _ = 0 := by simp [leviFormDiag, leviFormRe_apply, fderiv_re]

omit [CompleteSpace F] in
theorem leviFormDiag_norm_sq_id (w u : F) : leviFormDiag (fun x : F ↦ ‖x‖ ^ 2) w u = ‖u‖ ^ 2 := by
  let := InnerProductSpace.rclikeToReal ℂ F
  have second (v : F) : fderiv ℝ (fderiv ℝ fun x : F ↦ ‖x‖ ^ 2) w v v = 2 * ‖v‖ ^ 2 := by
    rw [fderiv_norm_sq, ← FunLike.coe_smul, ContinuousLinearMap.fderiv, two_mul,
      ← real_inner_self_eq_norm_sq]
    exact two_nsmul _
  simp [leviFormDiag, leviFormRe_apply, second, norm_smul]
  ring

end SeveralVariables
