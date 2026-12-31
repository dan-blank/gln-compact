import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Summands.Defs
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Moduli.UniformOverCells

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Inner.Folding

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Ground.Cell (limit)
open Robustness.Compare (Wish Facts)

variable {B : Ground} {P J : Type} [Limit.Divisors P] {d N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter}
  {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]

open Robustness.Covers (Cvx)
open Robustness.Compare (hit)

theorem rk_ker {K : Type} [OpField K] {G n} {R : Weak.Rows K G n 𝕏.self.all.sec} {M : RamanujanBound.GrMod (𝕏.self.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {ι s} {a b : Deg H} (of : R.IsRowMatrixModel M ι) (p : G a) (q : G b)
    (m : s ∈ 𝕏.self.all.sec ↑(b - a)) : Rk (⊤ : Submodule Kᵐᵒᵖ (M.obj a)) ⊥ = .ofReal (R.dim a) ∧ Rk (hit M a b s).ker ⊥ = .ofReal (R.dim a - Mx.rk (R.act a b s)) := by
  have rank {b s} (q : G b) (m : s ∈ 𝕏.self.all.sec ↑(b - a)) := (of.shows p).rank (f := hit M a b s) (of.shows q).ker (R.mul_one m) (of.comm p q m)
  have top := rank p (R.one a)
  rw [LinearMap.range_eq_top.2 fun v => ⟨v, by simp [hit, Tests.Filtration.of_one, M.act_one]⟩] at top
  refine ⟨top, ?_⟩
  rw [ENNReal.ofReal_sub _ (Mx.rk_nonneg _)]
  exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (by rw [add_comm, ← rank q m, Rk.range_add_ker]; exact top)

theorem kernels_total {ι : Type} [Fintype ι] [DecidableEq ι] {𝕋 : Summit.Near.EvenSiteBaseChange 𝕏.self} {χ} {T : ι → Leaf H 𝕋 χ} (Γ : Robustness.Values.Bed H 𝕋) {κ} (of : Γ.R.IsRowMatrixModel (total T) κ) {a v : Deg H} {ω}
    (am : Weak.ample H a) (pos : 0 ≤ ω) : ((∀ l, (T l).Γ.R.dim a ≤ ω) → Γ.R.dim a ≤ Fintype.card ι * ω) ∧ (Cvx v → (∀ l, (T l).Γ.R.Kernels a v ω) → Γ.R.Kernels a v (Fintype.card ι * ω)) := by
  have key {U x} (A : ∀ l, Submodule 𝕋.base.Cᵐᵒᵖ ((T l).V.obj a)) (e : Rk (U : Submodule 𝕋.base.Cᵐᵒᵖ ((total T).obj a)) ⊥ = .ofReal x) (mem : ∀ v ∈ U, ∀ l, (v l).1 ∈ A l)
      (le : ∀ l, Rk (A l) ⊥ ≤ .ofReal ω) : x ≤ Fintype.card ι * ω := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← e]
    exact (side_le (fun l => (T l).Y.row a) A (fun _ => ⊥) (fun _ => true) true (U := U) (U' := ⊥) fun v m => ⟨fun l _ => mem v m l, fun z => funext fun l => Subtype.ext (z l rfl)⟩).trans
      ((sum_le_sum fun l _ => le l).trans_eq (by simp))
  refine ⟨fun k => key (fun _ => ⊤) (rk_ker of (Γ.good am) (Γ.good am) (Γ.R.one a)).1 (fun _ _ _ => trivial) fun l =>
    (rk_ker (T l).of am am (Γ.R.one a)).1.trans_le (ENNReal.ofReal_le_ofReal (k l)), fun cv k s m unit => ?_⟩
  have step := Summit.Model.Over.mem_step m a
  refine sub_le_iff_le_add'.1 (key (fun l => (hit (T l).V a (a + v) s).ker) (rk_ker of (Γ.good am) (Γ.G.add (Γ.good am) cv) step).2 (fun u (z : _ = _) l => ?_) fun l =>
    (rk_ker (T l).of am ((Weak.ample H).add am cv) step).2.trans_le (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.2 (k l s m unit))))
  rw [LinearMap.mem_ker, ← sectionAction_total_apply, z]; rfl

theorem kernels_less {𝕋 : Summit.Near.EvenSiteBaseChange 𝕏.self} (Γ : Robustness.Values.Bed H 𝕋) {a u v : Deg H} {ω} (k : Γ.R.Kernels a u ω) (am : Weak.ample H a) (cv : Cvx v) (le : Cvx (u - v)) :
    Γ.R.Kernels a v ω := fun s m unit => by
  obtain ⟨z, mem, one⟩ := 𝕏.self.exists_central le
  have := k (z * s) (by simpa using 𝕏.self.all.mul mem m) (one.mul unit)
  grw [← Γ.R.mul (Γ.G.add (Γ.good am) cv) (Summit.Model.Over.mem_step m a) (by rwa [add_sub_add_left_eq_sub]), Mx.rk_mul_le_right] at this; exact this

end FormsAsCovers.Summit.Prime.Inner.Folding
