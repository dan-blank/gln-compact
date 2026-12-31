import PCurvature.Basic.BaseChange
import PCurvature.Basic.Operations
import PCurvature.Basic.Tame.LaurentCriterion

noncomputable section
namespace PCurvatureTheory.Sys
open Polynomial Matrix Tameness
open scoped PowerSeries
variable {K ι κ : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {S : Sys K ι} {T : Sys K κ}

theorem Tame.reindex (h : S.Tame) (e : κ ≃ ι) : (S.reindex e).Tame := tame_of_loc h.1 fun x _ => (loc_of_tame h x).reindex e

theorem Tame.scale (h : S.Tame) {c : K[X]} (hc : c.Splits) (h0) : (S.scale c h0).Tame := by
  refine tame_of_loc (hc.mul h.1) fun x hx => ?_
  convert loc_of_tame h x using 1
  have := hx c (by rintro rfl; simp at h0)
  ext i j
  simp [pull_apply, Sys.scale]
  field_simp

theorem Tame.tensor (h : S.Tame) (hT : T.Tame) : (S.tensor T).Tame := by
  refine tame_of_loc (h.1.mul hT.1) fun x hx => ?_
  convert (loc_of_tame h x).tensor (loc_of_tame hT x) using 1
  have := hx _ S.q_ne_zero
  have := hx _ T.q_ne_zero
  ext i j
  by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;> simp [pull_apply, Sys.tensor, one_apply, h1, h2] <;> field_simp

end PCurvatureTheory.Sys
