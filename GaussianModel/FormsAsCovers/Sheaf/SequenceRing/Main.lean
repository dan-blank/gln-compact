import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.Columns
import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf.Tower

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Filter Topology FormsAsCovers.Sheaf.Ring Polynomial CategoryTheory
open Grand.GradedComplexes (Rees)

variable {I G β ι ι' κ : Type} [AddCommGroup G] [Module ℚ G] [Fintype β] [Fintype ι] [Fintype ι'] (T : Tower I G)

def Grows : Prop := ∃ e, ∀ᶠ J in atTop, ∀ᶠ i in T.𝒰, Sheaf.Grows (T.Y i).toPads (T.deg i (T.h J)) e

theorem unit_le (i J) : Toric.seg (((J : ℕ) : ℚ)⁻¹ • T.φ i) ≤ T.deg i (T.h J) := fun v => by simp [seg_eq, H_nonneg]

variable {T} in
theorem Grows.matches (h : T.Grows) {c} (hard : RamanujanBound.HardWith (lin T.K) c) {s : β → T.Seq} (mem : ∀ k, ∃ a, s k ∈ T.filt a) : T.whole.Matches s := by
  obtain ⟨e, h⟩ := h
  choose a mem using mem
  refine (((eventually_gt_atTop 0).and (eventually_all.2 fun k => T.eventually_le (a k))).mono fun n ⟨n0, l⟩ Z ε pos => ?_).frequently
  obtain ⟨R, pigeon⟩ := exists_matching c e (Option β) (n + 1) Z pos
  refine ⟨R, (h.and (eventually_gt_atTop R)).mono fun J ⟨h, big⟩ => h.mono fun i grows => ?_⟩
  have h0 := (T.absorbs_h i J).nonneg
  choose q deg coef val using fun k => exists_polynomial (J := n * J) (ψ := (J : ℚ)⁻¹ • T.φ i) ((T.nef_h J i).natCast_smul n) <|
    Pads.𝒜_mono _ (fun v => (l k i v).trans <| by
      have := T.f_nonneg i v
      have : (0 : ℝ) < J := mod_cast (by omega : 0 < J)
      simp [seg_eq]; field_simp; nlinarith) (mem k i)
  replace coef k j : (q k).coeff j ∈ (T.Y i).𝒜 (((n + 1 : ℕ) : ℝ) • T.deg i (T.h J)) :=
    Pads.𝒜_mono _ (by grw [T.unit_le i J, Nat.cast_succ, add_smul, one_smul]) (coef k j)
  obtain ⟨M, hM⟩ := pigeon (Y := (T.Y i).toPads) (J := n * J) (fun k => k.elim (X - C (T.ξ J i)) q) hard (T.Y i).axioms h0 grows (by nlinarith) <| Option.forall.2
    ⟨⟨(natDegree_X_sub_C_le _).trans (by nlinarith), fun j => Pads.𝒜_mono _ (le_self_nsmul h0 (by simp)) <| by
      rw [Option.elim, coeff_sub, coeff_X, coeff_C]
      refine sub_mem ?_ ?_ <;> split_ifs
      exacts [Pads.𝒜_mono _ h0 (by simpa using (T.Y i).const_mem 1), zero_mem _, (T.Y i).unit_mem ((Toric.lin_le_seg _).trans (T.unit_le i J)), zero_mem _]⟩,
      fun k => ⟨deg k, by simpa only [Nat.cast_smul_eq_nsmul] using! coef k⟩⟩
  exact ⟨q, deg, coef, val, M, hM, by simp⟩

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

variable {T} in
def Base.Splits (𝔹 : T.Base) (S : Set G) : Prop := ∃ n : ℕ, ∃ᶠ r : ℚ in 𝓝[>] 0, ∃ e, T.Nef e ∧ (∀ i, 0 ≤ T.deg i e) ∧ (∀ i, T.deg i e ≤ (n : ℝ) • T.deg i T.H) ∧
  ∀ a ∈ S, T.Nef (a - r • (T.H + T.f) - e) ∧ ∀ i, ∀ φ ∈ Toric.points (T.deg i (a - r • (T.H + T.f) - e)), (T.Y i).unit φ ∈ 𝔹.B i

end FormsAsCovers.Sheaf.Tower
