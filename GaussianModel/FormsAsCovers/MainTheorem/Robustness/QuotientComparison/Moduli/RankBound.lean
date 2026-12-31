import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.SmallDegree

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values.Bed

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Compare
open Summit.Model.Over
open Robustness.Covers (Cvx)
open Products.Rough (ex dm HasLengths)

variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange Y} (Γ : Bed H 𝕋) {a v p : Deg H} {r : ℝ}

theorem rank_le {s} (k : Γ.R.Kernels a v r) (c : Cvx v) (m : s ∈ Y.all.sec v) : Γ.R.dim a * ‖Y.fn s‖ ≤ Mx.rk (Γ.R.act a (a + v) s) + r := by
  have odd : Laurent.Lies (.range TestsBoundedBy.odd) (Γ.R.act a a 1) := lies_pi.2 fun i => lies_pi.2 fun j =>
    (Weak.lies_of_spare countable_empty fun g _ => congrFun₂ ((Γ.smul g (Γ.R.one a)).symm.trans (congrArg _ (smul_one g))) i j).mono (by simp)
  have const c : Mx.rk (Γ.R.act a a (Y.const c)) ≤ ‖UltraPower.mk late c‖ * Γ.R.dim a := by
    rw [Γ.const, Mx.rk_smul (a := Γ.R.act a a 1) ((lies_ev _).apart odd disjoint_halves), rkOf_field, norm_hom, 𝕋.change.j.rank_map]; rfl
  obtain ⟨z, n, c, l, u⟩ := exists_completion c m
  have o : z * Y.const c ∈ Y.all.sec v := by simpa using Y.all.mul n (Y.const_mem_sec c)
  have := k _ (add_mem m o) u
  grw [Γ.R.add (mem_step m a) (mem_step o a), Mx.rk_add_le, ← Γ.R.mul' (fun h _ => h) (const_mem_sub c a) (mem_step n a), Mx.rk_mul_le_right, const] at this
  linarith [mul_le_mul_of_nonneg_right l (Γ.R.dim_nonneg a)]

end FormsAsCovers.Summit.Robustness.Values.Bed
