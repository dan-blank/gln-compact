import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.BaseDivisorRoot
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Poles.MixedPolytopes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open GaussianFoundations.Laurent Grand.Variety Filter Topology Model Model.Over Yoneda Yoneda.Sites
open Summit.Main (Given Choices)
open Grand.Limit (Divisors majorant)
open FormsAsCovers.Graph (graph)
open FormsAsCovers.Period.Over (extra)

local notation "Cvx" => Grand.Limit.IsConvex

variable {G : Given} {C : Choices G} {s θ : ℝ} {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {π : P → C.T.P} {u : C.T.P → ℝ}

section
variable {Y : GaussianFoundations.Flow} {τ : C.T.P → (Y → ℝ) →ₗ[ℝ] ℝ} (lies : Summit.Cover.Lies (C.pr · |>.det) τ)
include lies

theorem order_le {φ} {W : ℝ → ℝ} {p σ} (mem : φ ∈ Summit.Cover.mild Y) (cont : Continuous W) (le : ∀ y, |Y.pos y - s| ≤ 1 / 2 → φ y ≤ W (Y.pos y)) (near : |σ - -s| ≤ 1 / 10)
    (only : ∀ t, graph (C.pr p).det t ≠ 0 → t = σ) : τ p φ ≤ graph (C.pr p).det σ * (Grand.fdeg (Graph.base G.n) * Real.exp σ * W (-σ)) := by
  obtain ⟨M₀, -, top⟩ := Summit.Cover.exists_mild mem
  let e (x : ℝ) := Real.exp (x / 2 - |x|); have e0 (x) : 0 < e x := Real.exp_pos _
  obtain ⟨M, M0, large, low⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop M₀).and (eventually_ge_atTop (-(W (-σ) / e (-σ)))))).exists
  let g (x) := max (min (W x / e x) M) (M * min (5 * |x - s| - 3 / 2) 1)
  have tame : (g * e) ∘ Y.pos ∈ Summit.Cover.mild Y := ⟨2 * M, fun y => (abs_mul ..).trans_le (mul_le_mul (abs_le.2 ⟨le_max_of_le_right (by
    grw [← le_min (c := (-2 : ℝ)) (by linarith only [abs_nonneg (Y.pos y - s)] : _ ≤ 5 * |Y.pos y - s| - 3 / 2) (by norm_num : _ ≤ (1 : ℝ))]; linarith only),
      (max_le (min_le_right ..) (mul_le_of_le_one_right M0 (min_le_right ..))).trans (by linarith only [M0])⟩) (abs_of_pos (e0 _)).le (abs_nonneg _) (by positivity))⟩
  refine ((lies.mono mem tame fun y => (div_le_iff₀ (e0 _)).1 ?_).trans_eq ((lies.plain p (.mul (((cont.div (by fun_prop) (e0 · |>.ne')).min continuous_const).max (by fun_prop)) (by fun_prop)) tame).trans
    (tsum_eq_single σ fun t ne => mul_eq_zero_of_left (not_imp_comm.1 (only t) ne) _))).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (e0 _)).1 (max_le (min_le_left ..) ?_)) (by positivity)) (Graph.graph_nonneg ..))
  · have most : φ y / e (Y.pos y) ≤ M := ((div_le_iff₀ (e0 _)).2 (le_of_abs_le (top y))).trans large
    obtain l | l := le_total |Y.pos y - s| (1 / 2)
    exacts [le_max_of_le_left (le_min (div_le_div_of_nonneg_right (le y l) (e0 _).le) most), le_max_of_le_right (by rwa [min_eq_right (by linarith only [l]), mul_one])]
  grw [min_le_left, show |-σ - s| ≤ 1 / 10 by clear * - near; grind]; linarith only [low]

variable (C s) in
omit lies in
def ApproximatesThetaUnit : Prop := ∀ δ > 0, ∃ χ, ∀ p σ, Cancel.IsPlain (C.pr p).det → |σ - -s| ≤ 1 / 10 → graph (C.pr p).det σ ≠ 0 →
  |extra (C.T.place p).2 χ - Cancel.positiveProfileUnit (C.pr · |>.det) p| ≤ δ * Cancel.positiveProfileUnit (C.pr · |>.det) p

theorem hasBeams {good} (belts : Summit.Cover.HasUnitProfiles (C.pr · |>.det) τ good) (unit : ∀ ψ u, good ψ u → ∃ χ, u = fun p => extra (C.T.place p).2 χ) (s : ℚ) : ApproximatesThetaUnit C s := fun δ pos => by
  obtain ⟨𝒩, all, thetas, -⟩ := belts
  have d0 := FormsAsCovers.Cover.Link.field_degree_pos (n := Graph.base G.n)
  have cont : Continuous (Summit.Cover.thetaUnitProfile (Graph.base G.n)) := by have := (Graph.GraphBandOrders.decays_profile (Graph.base G.n) 0).choose_spec.continuous; unfold Summit.Cover.thetaUnitProfile; fun_prop
  obtain ⟨x, x0, low⟩ := (isCompact_closedBall (-s : ℝ) (1 / 10)).exists_forall_le' (cont.comp continuous_neg).continuousOn fun σ _ =>
    div_pos (mul_pos (Graph.GraphBandOrders.profile_pos (Graph.GraphBandOrders.le_two _) _) (Real.exp_pos _)) d0
  obtain ⟨k, small⟩ := ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (10 : ℝ) tendsto_natCast_atTop_atTop)).eventually_le_const (mul_pos pos x0)).exists
  obtain ⟨_, -, _, -, -, -, φ, mild, near, w, mem, eq⟩ := thetas s k
  obtain ⟨χ, rfl⟩ := unit _ w (all _ mem _ le_rfl)
  refine ⟨χ, fun p σ plain close on => ?_⟩
  obtain ⟨only, value⟩ := Cancel.beam_eq_graph_mul_profile (c := (C.pr · |>.det)) (lies.fixed p) plain on
  have a := order_le lies mild (cont.add_const (k + 10 : ℝ)⁻¹) (fun y l => by linarith only [(abs_le.1 (near y l)).2]) close only
  have b := order_le lies (neg_mem mild) (W := fun x => (k + 10 : ℝ)⁻¹ - _) (continuous_const.sub cont) (fun y l => by dsimp; linarith only [(abs_le.1 (near y l)).1]) close only
  have c := mul_le_mul_of_nonneg_left (small.trans (mul_le_mul_of_nonneg_left (low σ close) pos.le)) (mul_nonneg (Graph.graph_nonneg (C.pr p).det σ) (mul_pos d0 (Real.exp_pos σ)).le)
  replace eq := eq p (Graph.isFinite_of_graph (lies.fixed p) on)
  rw [value, show Graph.GraphBandOrders.profile (Graph.base G.n) σ = Grand.fdeg (Graph.base G.n) * Real.exp σ * Summit.Cover.thetaUnitProfile (Graph.base G.n) (-σ) by
    rw [Summit.Cover.thetaUnitProfile, neg_neg, Real.exp_neg]; field_simp]
  rw [map_neg] at b; dsimp only [Function.comp_apply] at c eq
  exact abs_le.2 ⟨by linarith only [b, c, eq], by linarith only [a, c, eq]⟩

end

variable (C u) in
def IsMixed : Prop := ∀ θ > 0, ∃ Δ, Grand.IsPolytope Δ ∧ ∀ p, |u p - Δ (C.base.val p)| ≤ θ * majorant p

variable [NeZero d]

end FormsAsCovers.Summit.Prime.Strong
