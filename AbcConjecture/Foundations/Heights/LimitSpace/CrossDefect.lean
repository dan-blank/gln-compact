module

public import AbcConjecture.Foundations.Heights.LimitSpace.Defs
import AbcConjecture.Foundations.Heights.Variables.Basic

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

namespace LimData
variable {R : Regime} (W : LimData R)
theorem crossDefect_nonneg {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (z x : W.X) : 0 ≤ W.cd 𝔭 z x := by
  rw [cd, BoxCone.ip_comm]
  exact sub_nonneg.2 (W.inner_le_busemann 𝔭 z x h𝔭)
theorem crossDefect_smul {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (g : GroupSeq) (z x : W.X) : W.cd 𝔭 (g • z) (g • x) = W.cd 𝔭 z x := by
  rw [cd, cd, W.ν_g 𝔭 g x h𝔭, W.b_g 𝔭 g z _ h𝔭, W.inner_smul_invariant]
private theorem limitSpace_busemann_zero {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (p) : W.auxiliaryFunction₃ 𝔭 0 p = 0 := by
  rw [← BoxCone.zero_smul' (0 : W.X), W.b_smul 𝔭 0 0 p h𝔭, NNReal.coe_zero, zero_mul]
theorem lipschitz_busemann_sub_le_norm_mul_dist {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (x : W.X) (p q) : W.auxiliaryFunction₃ 𝔭 x p - W.auxiliaryFunction₃ 𝔭 x q ≤ nrm x * dist p q := by
  simpa only [W.limitSpace_busemann_zero h𝔭, sub_zero] using W.b_lip 𝔭 x 0 p q h𝔭
theorem lipschitz_busemann_sub_le_dist_mul {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (x y : W.X) (p) :
    W.auxiliaryFunction₃ 𝔭 x p - W.auxiliaryFunction₃ 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  simpa only [W.b_base 𝔭 _ h𝔭, sub_zero] using W.b_lip 𝔭 x y p (W.ν 𝔭 0) h𝔭
theorem continuous_busemann {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) : Continuous fun q : W.X × W.B 𝔭 => W.auxiliaryFunction₃ 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (g := fun q => dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + nrm p.1 * dist q.2 p.2)
    (fun _ => dist_nonneg) (fun q => ?_) ?_
  · have h₁ := W.lipschitz_busemann_sub_le_dist_mul h𝔭 q.1 p.1 q.2
    have h₂ := W.lipschitz_busemann_sub_le_dist_mul h𝔭 p.1 q.1 q.2
    have h₃ := W.lipschitz_busemann_sub_le_norm_mul_dist h𝔭 p.1 q.2 p.2
    have h₄ := W.lipschitz_busemann_sub_le_norm_mul_dist h𝔭 p.1 p.2 q.2
    rw [dist_comm p.1 q.1] at h₂
    rw [dist_comm p.2 q.2] at h₄
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + nrm p.1 * dist q.2 p.2).tendsto' p 0 (by simp)
private theorem busemann_nu_le_norm_mul {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (x z : W.X) : W.auxiliaryFunction₃ 𝔭 x (W.ν 𝔭 z) ≤ nrm x * nrm z := by
  simpa only [W.b_base 𝔭 x h𝔭, sub_zero, W.ν_nrm 𝔭 z h𝔭] using W.lipschitz_busemann_sub_le_norm_mul_dist h𝔭 x (W.ν 𝔭 z) (W.ν 𝔭 0)
theorem busemann_nu_smul_self {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (t : ℝ≥0) (x : W.X) : W.auxiliaryFunction₃ 𝔭 x (W.ν 𝔭 (t • x)) = t * nrm x ^ 2 := by
  refine le_antisymm ((W.busemann_nu_le_norm_mul h𝔭 x _).trans_eq ?_) (le_of_eq_of_le ?_ (W.inner_le_busemann 𝔭 x _ h𝔭))
  · rw [BoxCone.nrm_smul]
    ring
  · rw [BoxCone.cone_inner_smul_right, BoxCone.nrm_sq]
theorem nu_eq_of_le_busemann {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) {x z : W.X} (hn : nrm x = nrm z)
    (h : nrm z ^ 2 ≤ W.auxiliaryFunction₃ 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have hd := W.dist_ν_sq 𝔭 x (W.ν 𝔭 z) h𝔭
  rw [W.ν_nrm 𝔭 z h𝔭, hn] at hd
  have zero : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 zero)).symm
end LimData

end AbcFoundations.Heights
