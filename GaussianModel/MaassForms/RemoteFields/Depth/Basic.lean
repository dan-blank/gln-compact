import GaussianModel.MaassForms.RemoteFields.Depth.Defs

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] {I ι κ : Type} [Finite ι] [Finite κ]

section
variable (v : L.Place) (a : ℝ) (f : Mat ι κ) (X X' Y Y' : L.Sub ι)

theorem rkAt_eq {X : L.Sub ι} (b : Bdl X) : rkAt v a f X = Nat.card κ - tail ((Sheaf.sheaf X).map f) v a := by rw [rkAt, tailOf_eq f b]
@[simp] theorem rkAt_nonneg : 0 ≤ rkAt v a f X := sub_nonneg.2 (tailOf_le_card ..)
theorem rkAt_le_card : rkAt v a f X ≤ Nat.card κ := sub_le_self _ (tailOf_nonneg ..)
theorem rkAt_le_rk : rkAt v a f X ≤ rk (X.map f) := sub_le_comm.1 (le_tailOf ..)
theorem rk_val_le_rkAt : rk ((val v X).map f) ≤ rkAt v a f X := le_sub_comm.1 (tailOf_le_val ..)
theorem rkAt_le_add_excess : rkAt v a f X ≤ rkAt v a f X' + exc X X' := by unfold rkAt; linarith [tailOf_le f X' X v a]
theorem monotone_rkAt : Monotone (rkAt v · f X) := fun _ _ h => sub_le_sub_left (antitone_tailOf f X v h) _

@[gcongr] theorem rkAt_mono {a b : ℝ} {X X' : L.Sub ι} (h : a ≤ b) (l : X ≤ X') : rkAt v a f X ≤ rkAt v b f X' :=
  (monotone_rkAt v f X h).trans (by simpa [excess_eq_zero₂.2 l] using rkAt_le_add_excess v b f X X')

@[fun_prop] theorem continuous_rkAt : Continuous (rkAt v a f) := continuous_const.sub (continuous_tailOf f v a)

@[fun_prop] theorem _root_.Measurable.rkAt {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a) :
    Measurable fun x => rkAt (v x) (a x) f X := by unfold Remote.rkAt; fun_prop

theorem ae_rkAt_zero : ∀ᵐ v : L.Place, rkAt v 0 f X = rk ((val v X).map f) := (ae_tailOf_zero f X).mono fun v h => by simp [rkAt, h]

theorem rkAt_neutral {X : L.Sub ι} (n : Neutral X) : rkAt v a f X = rk (X.map f) :=
  (rkAt_le_rk ..).antisymm (by simpa [← val_map v f n] using rk_val_le_rkAt v a f X)

@[simp] theorem rkAt_perm (g) : rkAt v a f (perm g X) = rkAt v a f X := by
  refine congrFun (Continuous.ext_on Degrees.dense (f := fun X : L.Sub ι => rkAt v a f (perm g X)) (by fun_prop) (continuous_rkAt v a f) fun X b => ?_) X
  simp only [rkAt_eq v a f b, rkAt_eq v a f (Invariant.bdl_perm g b)]
  rw [← tail_move g ((Sheaf.sheaf X).map f), Hom.map_map, Sheaf.move_sheaf]

theorem rk_le_meetAt : rk (X ⊓ Y) ≤ meetAt v a X Y := by
  have := rkAt_le_rk v a (.fst + .snd) (X.prod Y)
  rw [← Lin.Sub.sup_eq_map] at this; unfold meetAt; linarith [rk_sup_add_inf X Y]

@[simp] theorem meetAt_nonneg : 0 ≤ meetAt v a X Y := (rk_nonneg _).trans (rk_le_meetAt ..)
theorem antitone_meetAt : Antitone (meetAt v · X Y) := fun _ _ h => sub_le_sub_left (monotone_rkAt v _ _ h) _

theorem meetAt_le_add_excess : meetAt v a X Y ≤ meetAt v a X' Y' + exc X X' + exc Y Y' := by
  have e : X'.prod Y' ⊓ X.prod Y = (X' ⊓ X).prod (Y' ⊓ Y) := by ext; simp; tauto
  have := rkAt_le_add_excess v a (.fst + .snd) (X'.prod Y') (X.prod Y)
  simp only [excess_eq_rank_sub_rank_inf₂, e, rk_prod, meetAt, inf_comm X', inf_comm Y'] at *; linarith

@[gcongr] theorem meetAt_mono {a b : ℝ} {X X' Y Y' : L.Sub ι} (h : b ≤ a) (x : X ≤ X') (y : Y ≤ Y') : meetAt v a X Y ≤ meetAt v b X' Y' :=
  (antitone_meetAt v X Y h).trans (by simpa [excess_eq_zero₂.2 x, excess_eq_zero₂.2 y] using meetAt_le_add_excess v b X X' Y Y')

@[fun_prop] theorem _root_.Continuous.meetAt {α : Type*} [TopologicalSpace α] {X Y : α → L.Sub ι} (x : Continuous X) (y : Continuous Y) :
    Continuous fun t => meetAt v a (X t) (Y t) := by unfold Remote.meetAt Lin.Sub.prod; fun_prop

@[fun_prop] theorem _root_.Measurable.meetAt {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a) :
    Measurable fun x => meetAt (v x) (a x) X Y := by unfold Remote.meetAt; fun_prop

@[simp] theorem meetAt_perm (g) : meetAt v a (perm g X) (perm g Y) = meetAt v a X Y := by simp only [meetAt, ← Lax.map_prod, rkAt_perm, Emb.rk_eq]
end

variable {𝒱 : Ultrafilter I} {v : I → L.Place} {a b : I → ℝ} {l : Filter ℝ} {c h : ℝ} {f : Mat ι κ} {X Y : I → L.Sub ι}

theorem tendsto_limUnder_of_mem {u : I → ℝ} {s t : ℝ} (m : ∀ i, u i ∈ Set.Icc s t) : Tendsto u 𝒱 (𝓝 (limUnder 𝒱 u)) := by
  obtain ⟨x, -, h⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒱.map u) (univ_mem' (f := (𝒱 : Filter I)) m)
  exact tendsto_nhds_limUnder ⟨x, h⟩

end Maass.Remote
