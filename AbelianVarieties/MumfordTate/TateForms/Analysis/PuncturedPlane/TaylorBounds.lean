import AbelianVarieties.MumfordTate.TateForms.Analysis.PuncturedPlane.Cusps

open Matrix Topology Filter Complex Metric Polynomial
open scoped Kronecker
noncomputable section
namespace MumfordTateTateForms.Q
open MumfordTateTateForms.V (UniversalCover₂)
variable {S : Finset ℂ} {x : Pl S} {K : IntermediateField ℚ ℂ} {n : ℕ} {Δ : Cusped K n} {F : Type} [Fintype F] [DecidableEq F]

theorem add_mem_ball_iff_mem_ball_sub {c a w : ℂ} {r : ℝ} : c + w ∈ ball a r ↔ w ∈ ball (a - c) r := by
  simp only [mem_ball, dist_eq_norm]; rw [show c + w - a = w - (a - c) by ring]

open Classical in
def translationChart (x0 : Pl S) (c a : ℂ) (r : ℝ) (h : ∀ s ∈ S, s ∉ ball a r) : OpenPartialHomeomorph ℂ (Pl S) where
  toFun w := if hw : c + w ∈ S then x0 else ⟨c + w, hw⟩
  invFun q := q.1 - c
  source := ball (a - c) r
  target := {q | q.1 ∈ ball a r}
  map_source' w hw := by
    have hS : c + w ∉ S := fun k => h _ k (add_mem_ball_iff_mem_ball_sub.2 hw)
    simp only [Set.mem_setOf_eq, dif_neg hS]; exact add_mem_ball_iff_mem_ball_sub.2 hw
  map_target' q hq := by
    apply add_mem_ball_iff_mem_ball_sub.1; rw [show c + (q.1 - c) = q.1 by ring]; exact hq
  left_inv' w hw := by
    have hS : c + w ∉ S := fun k => h _ k (add_mem_ball_iff_mem_ball_sub.2 hw)
    simp only [dif_neg hS]; ring
  right_inv' q hq := by
    have e : c + (q.1 - c) = q.1 := by ring
    have hS : c + (q.1 - c) ∉ S := by rw [e]; exact q.2
    simp only [dif_neg hS]; exact Subtype.ext e
  open_source := isOpen_ball
  open_target := isOpen_ball.preimage continuous_subtype_val
  continuousOn_toFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2
      ((continuous_const.add continuous_id : Continuous fun w : ℂ => c + w).continuousOn.congr fun w hw => ?_)
    have hS : c + w ∉ S := fun k => h _ k (add_mem_ball_iff_mem_ball_sub.2 hw)
    simp [Function.comp, dif_neg hS]
  continuousOn_invFun := (continuous_subtype_val.sub continuous_const).continuousOn

theorem lmW6_ball (p : Pl S) : ∃ r > 0, ∀ s ∈ S, s ∉ ball p.1 r := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 S.finite_toSet.isClosed.isOpen_compl p.1 p.2
  exact ⟨r, hr, fun s hs k => hb k hs⟩

theorem puncturedPlane_pathConnected : PathConnectedSpace (Pl S) :=
  isPathConnected_iff_pathConnectedSpace.1
    (S.countable_toSet.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num))

theorem puncturedPlane_locallyPathConnected : LocallyPathConnectedSpace (Pl S) := V.locPath_of_charts fun p => by
  obtain ⟨r, hr, h⟩ := lmW6_ball p
  exact ⟨translationChart p 0 p.1 r h, mem_ball_self hr⟩

attribute [local instance] puncturedPlane_pathConnected puncturedPlane_locallyPathConnected

theorem HolomorphicAtOnCover.holomorphicAtOnCover_of_analyticAt {g : ℂ → ℂ} {y : UniversalCover₂ x} (h : AnalyticAt ℂ g y.1.1) : HolomorphicAtOnCover (fun y => g y.1.1) y :=
  ⟨g, h, Eventually.of_forall fun _ => rfl⟩
theorem HolomorphicAtOnCover.congr {f g : UniversalCover₂ x → ℂ} {y} (h : HolomorphicAtOnCover f y) (e : g =ᶠ[𝓝 y] f) : HolomorphicAtOnCover g y := by
  obtain ⟨G, hG, hf⟩ := h
  exact ⟨G, hG, (e.and hf).mono fun _ k => k.1.trans k.2⟩
theorem HolomorphicAtOnCover.add {f g : UniversalCover₂ x → ℂ} {y} (h : HolomorphicAtOnCover f y) (k : HolomorphicAtOnCover g y) : HolomorphicAtOnCover (fun y => f y + g y) y := by
  obtain ⟨G, hG, hf⟩ := h; obtain ⟨H, hH, hg⟩ := k
  exact ⟨fun z => G z + H z, hG.add hH, (hf.and hg).mono fun _ e => by simp only [e.1, e.2]⟩
theorem HolomorphicAtOnCover.sub {f g : UniversalCover₂ x → ℂ} {y} (h : HolomorphicAtOnCover f y) (k : HolomorphicAtOnCover g y) : HolomorphicAtOnCover (fun y => f y - g y) y := by
  obtain ⟨G, hG, hf⟩ := h; obtain ⟨H, hH, hg⟩ := k
  exact ⟨fun z => G z - H z, hG.sub hH, (hf.and hg).mono fun _ e => by simp only [e.1, e.2]⟩
theorem HolomorphicAtOnCover.mul {f g : UniversalCover₂ x → ℂ} {y} (h : HolomorphicAtOnCover f y) (k : HolomorphicAtOnCover g y) : HolomorphicAtOnCover (fun y => f y * g y) y := by
  obtain ⟨G, hG, hf⟩ := h; obtain ⟨H, hH, hg⟩ := k
  exact ⟨fun z => G z * H z, hG.mul hH, (hf.and hg).mono fun _ e => by simp only [e.1, e.2]⟩
theorem HolomorphicAtOnCover.sum {ι : Type} (J : Finset ι) {f : ι → UniversalCover₂ x → ℂ} {y} (h : ∀ i ∈ J, HolomorphicAtOnCover (f i) y) :
    HolomorphicAtOnCover (fun y => ∑ i ∈ J, f i y) y := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using HolomorphicAtOnCover.holomorphicAtOnCover_of_analyticAt (g := fun _ => (0 : ℂ)) (y := y) analyticAt_const
  | @insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i J)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end MumfordTateTateForms.Q
