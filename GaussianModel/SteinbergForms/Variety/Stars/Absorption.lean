import GaussianModel.SteinbergForms.Variety.Stars
import GaussianModel.SteinbergForms.Variety.Stars.Dense
noncomputable section
namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Finset Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)
  {X : Sys Ω} {ε : ℝ}

theorem exists_thin_sections {N A : Ω.Sub Unit} (n : v.const N) (a : v.field A) (e : 0 < ε) :
    ∃ W, ∀ᶠ Z in Site.large, ∀ T ∈ v.frames, W ≤ T.width.least → Disjoint T.sites Z → ∃ Y, v.const Y ∧ Y ≤ N ⊓ T.space ∧ ∀ᶠ α : Cell G in G.thin,
      (rk (N ⊓ A) - 5 * ε) * (T.unit * α.area) ≤ exc Y (T.K v.pt α) ∧ exc Y (A ⊔ T.K v.pt α) ≤ 2 * ε * (T.unit * α.area) := by
  obtain ⟨B, b, near⟩ := v.exists_near_exprAt (Class.inf _ (v.const_le n) a) e
  obtain ⟨k, g, R, r, (eq : R.relImage (Frame.block (g · |>.frame) (g · |>.cell) v.pt) = B)⟩ := Class.adjoin_iff_pi.1 b
  obtain ⟨C, h⟩ := S.abs_relImage fun i => (g i).fits.toWide
  obtain ⟨δ, low, d⟩ := (((Frame.eventually_dist_block_lower (g · |>.frame) (g · |>.cell) e).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  refine ⟨max (C / ε) ‖∑ i, (g i).frame.width‖, ?_⟩
  filter_upwards [eventually_on N, eventually_on A, eventually_on R, eventually_all.2 fun i => Site.eventually_subset (g i).frame.countable]
    with Z on oa or sub T m w dj
  have di i := dj.mono_right (sub i)
  have t := T.rk_pos
  replace h {X} (x : v.const X) (o : On Z X) := abs_le.1 ((h T (v.subset m) di R X _ (On.compl or dj) (On.compl o dj)
    (v.tendsto_excess₂ (v.values_relImage r (v.values_block (g · |>.mem) _)) (.const x))).trans
      ((div_le_comm₀ e T.width_pos.least).1 (le_of_max_le_left w)))
  have h₁ := (h (Class.bot _) (Class.bot _)).1
  have h₂ := (h n on).2
  rw [eq, pow_unit] at h₁ h₂
  set Y := R.relImage (T.diagonals (g · |>.frame) (g · |>.cell))
  have y : v.const (Y ⊓ T.space ⊓ N) := Class.inf _ (Class.inf _ (Class.relImage _ r (Class.pi _ fun i => v.const_D m (g i).mem (di i)
    ((g i).fits.of_width_le (v.subset m) ((single_le_sum (fun j _ => (g j).frame.width_pos.le) (mem_univ i)).trans (Width.le_of_norm_le (le_of_max_le_right w))))
      (g i).fits)) (v.const_space m)) n
  have big : (rk (N ⊓ A) - 4 * ε) * rk T.space ≤ rk (Y ⊓ T.space ⊓ N) := by
    rw [excess_bot₂, excess_bot₂] at h₁
    rw [excess_eq_rank_sub_rank_inf₂, sub_div] at h₂
    rw [← le_div_iff₀ t]
    linarith [rk_le_rk_add_excess (N ⊓ A) B, dist_eq_excess_add_excess (N ⊓ A) B, excess_mono₃ (le_refl B) (inf_le_left : N ⊓ A ≤ N)]
  refine ⟨_, y, by order, ?_⟩
  have := G.vol_pos T.width_pos; have := T.unit_pos
  filter_upwards [v.le_hull_pad m (ε := ε * G.vol T.width) (by positivity), S.thin_fits (v.subset m), Cell.thin_ne_zero,
    eventually_all.2 fun i => ((g i).cell.inside_lower d).inGraphs] with α l f z i
  have p := Cell.area_pos.2 z
  constructor
  · grw [pad, Sys.hull_sys, S.exc_K f, rawHull_le (by positivity) y, excess_of_ge₂ (inf_le_of_left_le inf_le_right), ← big, T.rk_space] at l
    field_simp at l; linarith
  · have o : On T.sitesᶜ (R.relImage (Frame.block (g · |>.frame) (fun i => (g i).cell.lower δ) v.pt)) :=
      Class.relImage _ (On.compl or dj) (Class.pi _ fun i => On.compl (Frame.on_K ..) (di i))
    have j := T.relImage_diagonals_le di i (On.compl or dj) v.pt
    have c : dist (R.relImage (Frame.block (g · |>.frame) (fun i => (g i).cell.lower δ) v.pt)) B ≤ ε :=
      eq ▸ (dist_relImage ..).trans (by simpa using low v.pt)
    generalize R.relImage (Frame.block (g · |>.frame) (fun i => (g i).cell.lower δ) v.pt) = B' at o j c
    replace j : Y ⊓ T.space ⊓ N ≤ T.space ⊓ B' ⊔ T.K v.pt α := by
      rw [inf_sup_assoc_of_le _ (T.K_le ..)]; rw [pow_unit] at j; exact inf_le_of_left_le (le_inf inf_le_right (inf_le_of_left_le j))
    replace c : exc B' A ≤ 2 * ε := by
      linarith [excess_mono₃ (le_refl B') (inf_le_right : N ⊓ A ≤ A), excess_le_dist₂ B' (N ⊓ A), dist_triangle_right B' (N ⊓ A) B]
    grw [j, excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, sup_comm, excess_inf_sup_of_on_compl₂ T.on_space (T.on_K ..) o (On.compl oa dj), S.exc_K f, c]
    linarith

variable (o : X.Over v.const v.field) (e : 0 < ε)
include o e

end SteinbergForms.Variety.Var
