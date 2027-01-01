import GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms
import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.RanksVolumes
import GaussianModel.FormsAsCovers.ShtukaGraph.Measure.Defs
import GaussianModel.AllRanks.ShtukaLowerBound.CubeVolume

noncomputable section
namespace FormsAsCovers.Summit.Lengths
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety FormsAsCovers.Sheaf.Ring Filter Topology Finset
open Grand.Toric (seg)
open Grand.Lower (cube isPolytope_cube cube_nonneg)
open scoped ENNReal

variable {K F E E' ι β γ : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] {d d' : ℕ}

section
variable (X : Variety K E d) {D C : Val E → ℝ}

theorem exists_cube : ∃ e : Fin d → E, 0 < X.vol (cube e) := by
  obtain ⟨s, ne, eq⟩ := X.polytope
  have := (vol_pos X).trans_le (vol_mono X (W := cube fun φ : s => φ.1) (eq.le.trans fun G => sup'_le _ _ fun φ m =>
    (le_max_left ..).trans (single_le_sum (fun (φ : s) _ => Toric.seg_nonneg φ.1) (mem_univ ⟨φ, m⟩) G)))
  rw [X.vol_eq (isPolytope_cube _), div_pos_iff_of_pos_right (by positivity), cube, Chow.of_sum fun _ _ => Toric.isToric_seg _, Fintype.sum_pow, map_sum] at this
  obtain ⟨e, -, pos⟩ := exists_lt_of_sum_lt (sum_const_zero.trans_lt this)
  refine ⟨(e ·), ?_⟩
  rw [X.vol_eq (isPolytope_cube _)]
  rw [cube, Chow.of_sum fun _ _ => Toric.isToric_seg _, Fintype.sum_pow, map_sum]
  refine div_pos (sum_pos' (fun p _ => ?_) ⟨id, mem_univ _, pos⟩) (by positivity)
  cases d
  · simpa using pos.le
  rw [Fin.prod_univ_succ]
  exact Place.num_nonneg _ (Toric.seg_nonneg _) (prod_mem fun _ _ => Place.of_mem_nef (Toric.isPolytope_seg _))

end

variable [OpField F] [Consts K F] [HasPoints K F] {A : Chart K F E d} {B : Chart K F E' d'} {f : E →+ E'} {C D : Val E → ℝ}
  {U : Submodule (Values K)ᵐᵒᵖ A.variety.Amb} {V : Submodule (Values K)ᵐᵒᵖ B.variety.Amb}

variable (A B f C) in
abbrev Paired := IsPair (UltraPower F late) A.variety.Γ fun D => B.variety.Γ fun G => (D + C) (G.comp f)

variable (h : A.Maps B id f) (same : ∀ {Q}, IsPolytope Q → (B.variety.vol fun G => Q (G.comp f)) = A.variety.vol Q)
include h

include same

variable [Fintype ι] [Finite β] {D : ι → Val E → ℝ} (poly : ∀ j, IsPolytope (D j))
include poly

end Lengths

end FormsAsCovers.Summit
