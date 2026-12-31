import GaussianModel.Foundations.Categories.FirstLimit.Basic
import GaussianModel.Foundations.Categories.Completion.Basic

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Filter Topology Statement Bridge
variable {κ : Type} [Finite κ] {x r r' c c' δ δ' : ℝ}

section
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {Q Q' W : C} {R : SumSubobject W κ}

def HasNearbySubobjectOfBoundedHeight (R : SumSubobject W κ) (x r c δ : ℝ) : Prop := ∃ Q : C, IsBundle Q ∧ dist (rank Q) 1 < δ ∧ (h₀ Q 0 + h₁ Q 0) / x.exp < δ ∧
  ∃ X, dist X (up Q R) < r + δ ∧ -dgr X / x.exp < c + δ

theorem HasNearbySubobjectOfBoundedHeight.mono (h : HasNearbySubobjectOfBoundedHeight R x r c δ) (l : δ ≤ δ') (hr : r + δ ≤ r' + δ') (hc : c + δ ≤ c' + δ') : HasNearbySubobjectOfBoundedHeight R x r' c' δ' :=
  let ⟨Q, b, u, v, X, d, g⟩ := h; ⟨Q, b, u.trans_le l, v.trans_le l, X, d.trans_le hr, g.trans_le hc⟩

theorem constant_iff_h₀ (b : IsBundle Q) : IsConstant Q ↔ h₀ Q 0 + h₁ Q 0 = 0 := by
  rw [constant_iff, ← neg_zero, ← h₀_le_iff b]; grind [h₁_eq b 0, h₀_nonneg Q 0, h₁_nonneg Q 0]

variable {L : Lin} [World L] (K : Completion C L) {l : List (Letter C)} (h : l.Nodup) (u : W ⟶ word (factor C) l) [IsIso u]

theorem dist_chart (c : Chart L W) (X Y : SumSubobject W κ) : dist (c X) (c Y) = dist X Y := by
  rw [dist_eq_rk, dist_eq_rank_sup_sub_rank_inf, ← c.rk_eq, ← c.rk_eq, c.map_sup, c.map_inf]

theorem Completion.exists_placed (q : Spectator Q) (X : SumSubobject (Q ⊗ W) κ) (R) :
    ∃ m Y, K.Has m Y ∧ dist Y ((K.φ l h).pull u R) = dist X (up Q R) ∧ ht Y ≤ -dgr X := by
  obtain ⟨s, n⟩ := Infinite.exists_notMem_finset (l.map Prod.fst).toFinset
  have d : ((s, ⟨Q, q⟩) :: l).Nodup := h.cons fun m => n (List.mem_toFinset.2 (List.mem_map_of_mem m))
  refine ⟨_, _, ⟨d, push (Q ◁ u) X, rfl⟩, ?_, by simpa using K.ht_le _ d (push (Q ◁ u) X)⟩
  rw [Chart.pull_apply, ← K.cons d h, dist_chart, up_push]; exact dist_push_iso (Q ◁ u) ..

end

namespace LimitCategory.SumTo
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} {Λ : LimitCategory C ξ} {F : TameSeq C ξ} {R : ∀ n, SumSubobject (F.obj n) κ}
  {Y : SumSubobject (Λ.lim.obj F) κ} (h : Λ.SumTo R Y)
include h

theorem up (Q : TameSeq C ξ) : Λ.SumTo (F := Q ⊗ F) (fun n => up (Q.obj n) (R n)) (Bridge.push (μ Λ.lim Q F) (up _ Y)) :=
  (congrArg _ ((pushHom _).map_reindex ..)).mpr (((Λ.sumTo_top (F := Q)).tensor h).reindex (.punitProd κ))

theorem exists_spectator (k : ∀ δ > 0, ∀ᶠ n in hyperfilter ℕ, HasNearbySubobjectOfBoundedHeight (R n) (x + ξ n) r c δ) :
    ∃ Q X, Spectator Q ∧ dist X (Bridge.up Q Y) ≤ r ∧ -dgr X ≤ c * x.exp := by
  have _ n : Nonempty (Σ Q : {Q : C n // IsBundle Q}, SumSubobject (Q.1 ⊗ F.obj n) κ) := ⟨⟨_, Rules.bundle_unit⟩, ⊤⟩
  obtain ⟨δ, -, t, k⟩ := exists_slow_pos k
  obtain ⟨q, k⟩ := (skolem (P := fun n (q : Σ Q : {Q : C n // IsBundle Q}, SumSubobject (Q.1 ⊗ F.obj n) κ) => dist (rank q.1.1) 1 ≤ δ n ∧
      (h₀ q.1.1 0 + h₁ q.1.1 0) / (ξ n).exp ≤ δ n * x.exp ∧ dist q.2 (Bridge.up _ (R n)) ≤ r + δ n ∧ -((c + δ n) * x.exp) ≤ dgr q.2 / (ξ n).exp)).1 <|
      k.mono fun n ⟨Q, b, u, v, X, d, g⟩ => by
        rw [add_comm x, Real.exp_add, ← div_div, div_lt_iff₀ x.exp_pos] at v g
        exact ⟨⟨⟨Q, b⟩, X⟩, u.le, v.le, d.le, by simpa [neg_le, neg_div] using g.le⟩
  simp only [eventually_and] at k
  obtain ⟨u, v, d, g⟩ := k
  replace u := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) u t)
  replace v := squeeze_zero' (.of_forall fun n => div_nonneg (add_nonneg (h₀_nonneg ..) (h₁_nonneg ..)) (ξ n).exp_nonneg) v (by simpa using t.mul_const _)
  let Q : TameSeq C ξ := ⟨fun n => (q n).1, fun n => (q n).1.2, ⟨_, u.eventually_le_const one_lt_two⟩,
    fun δ p => ⟨0, by simpa [div_le_iff₀, Real.exp_pos] using v.eventually_le_const p⟩⟩
  obtain ⟨X, -, k, l⟩ := Λ.exists_lim (F := Q ⊗ F) (X := fun n => (q n).2) (.of_tendsto ((t.const_add c).mul_const _).neg g)
  refine ⟨Λ.lim.obj Q, Bridge.push (inv (μ Λ.lim Q F)) X, ⟨(constant_iff_h₀ (Λ.bundle Q)).2 ?_, tendsto_nhds_unique (Λ.tendsto_rank_obj Q) u⟩, ?_, ?_⟩
  · exact tendsto_nhds_unique ((Λ.tendsto_h₀ Q 0).add (Λ.tendsto_h₁ Q 0)) (by simpa [add_div] using v)
  · rw [← dist_push_iso (μ Λ.lim Q F), push_push, IsIso.inv_hom_id, push_id, ← add_zero r]
    exact le_of_tendsto_of_tendsto (k.tendsto_dist (h.up Q)) (t.const_add r) d
  · rw [size_push]; linarith

end LimitCategory.SumTo
end GaussianFoundations.Cat
