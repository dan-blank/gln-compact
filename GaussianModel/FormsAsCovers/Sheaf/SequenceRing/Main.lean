import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.Columns
import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf.Tower

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Filter Topology FormsAsCovers.Sheaf.Ring Polynomial CategoryTheory
open Grand.GradedComplexes (Rees)

variable {I G β ι ι' κ : Type} [AddCommGroup G] [Module ℚ G] [Fintype β] [Fintype ι] [Fintype ι'] (T : Tower I G)

theorem rank_le {m : κ → ι → T.Seq} {m' : κ → ι' → T.Seq} (J n w) (h : ∀ j, ∃ j', ∀ k, m' k j' = T.ξ J ^ n * m k j) :
    T.rank m (fun _ => w) ≤ T.rank m' fun _ => w := (T.tends_rank ..).le (T.tends_rank ..) <| .of_forall fun i => by
  rw [image_eq, image_eq, ← gauge_map_eq Rk (f := act _ _ (T.ξ J i ^ n)) fun _ _ => (((T.Y i).unit.val_isUnit _).pow n).smul_left_cancel.1]
  refine Rk.mono_left (Submodule.map_le_iff_le_comap.2 (gens_le.2 (Set.forall_mem_range.2 fun j ξ x => ?_)))
  obtain ⟨j', e⟩ := h j
  simpa [e, mul_smul] using! mem_gens (Set.mem_range_self (f := fun j k => m' k j i) j') x

variable [DecidableEq G]

abbrev pencil (J : ℕ) : Pencil T.ring where
  deg := (J : ℚ)⁻¹ • T.f
  x := .of _ ((J : ℚ)⁻¹ • T.f) (T.ξ J) fun i => (T.Y i).unit_mem ((Toric.lin_le_seg _).trans (by simp [seg_eq]))
  y := .of _ ((J : ℚ)⁻¹ • T.f) 1 fun i => Pads.𝒜_mono _ (a := 0) (by rw [deg_smul]; exact smul_nonneg (by simp) (T.f_nonneg i)) (by simpa using (T.Y i).const_mem 1)
  x_mem := Rees.of_mem ..
  y_mem := Rees.of_mem ..
  x_comm := Rees.central (Rees.of_mem ..) fun a => by rw [Rees.val_of]; exact funext fun i => (T.Y i).commute_unit ..
  y_comm := Rees.central (Rees.of_mem ..) (by simp)

end FormsAsCovers.Sheaf.Tower
