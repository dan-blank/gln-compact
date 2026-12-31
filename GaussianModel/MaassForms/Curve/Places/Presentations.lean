import GaussianModel.MaassForms.Curve.Places.CloseSheaves
import GaussianModel.MaassForms.Curve.Places.Points
import GaussianModel.Foundations.Places.Main
import GaussianModel.Foundations.MovingDivisors.RegularDivisors.Convergence

namespace Maass.Curve.Actual

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology MeasureTheory Places

variable {Ω : Lin} [World Ω] [Sheaves Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  (W : v.IsFunctionFieldOf) {ι κ : Type} [Finite ι] [Finite κ] {T : Frame Ω G P} {F : Ω.Sheaf ι} {ε w : ℝ}

theorem exists_unseen (F : Ω.Sheaf ι) (p : 0 ≤ w) (e : 0 < ε) :
    ∃ A, v.Div A ∧ A.mass = w ∧ ∀ B ≤ A, rk (sat F) * ddeg (W.div B) - len F ((ideal (W.div B)).pow ι) ≤ ε := by
  let f (B : Divisor G P) := rk (sat F) * ddeg (W.div B) - lenMod (order (W.div B)) F
  have b : BddAbove (.range f) := ⟨height F, Set.forall_mem_range.2 fun B => by
    have := add_le_height (integrable_order (W.div B)) F
    rw [integral_order (W.div_nonneg B)] at this; linarith [hiddenDegree_nonneg F]⟩
  obtain ⟨E, h⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ B, f B) e)
  obtain ⟨A, d, m, j⟩ := v.exists_div E p
  refine ⟨A, d, m, fun B l => ?_⟩
  have : lenMod (order (W.div (B + E))) F = lenMod (order (W.div B)) F + lenMod (order (W.div E)) F := by
    refine .trans (integral_congr_ae ?_) (integral_add (integrable_lenTo F (integrable_order _)) (integrable_lenTo F (integrable_order _)))
    filter_upwards [ae_add W B E, ae_inf W B E, ae_zero W] with p a i z
    rw [(j.mono_left l).eq_bot, Divisor.bot_eq_zero, z] at i
    obtain ⟨z, -⟩ | ⟨z, -⟩ := min_eq_iff.1 i.symm <;> rw [a, z] <;> simp
  have k : rk (sat F) * _ - _ ≤ _ := le_ciSup b (B + E)
  rw [this, map_add, map_add] at k
  rw [← lenMod_order (W.div_nonneg B)]; simp only [f] at h k; linarith

theorem close_jets {s : Set (Divisor G P)} (u : Divisor.Uniform s) (m : T ∈ v.frames) (e : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ E ∈ s, v.Div E →
    E.mass + α.mass ≤ T.width → Close (ε * (T.unit * α.mass)) (sheaf (T.K (α.about v.pt)) ⊔ sheaf (T.K E))
      (sheaf (T.K (α.about v.pt)) ⊔ sheaf (T.K 0) ⊓ ideal (W.div E)) := by
  have := W.isRich
  filter_upwards [W.len_jets u T.width e] with α h E i d l
  refine ⟨?_, mul_assoc ε .. ▸ h T m le_rfl E i d l⟩
  have j := v.disjoint_about d α
  have := T.K_inf (E := α.about v.pt) (E' := E) (by simpa [Divisor.sup_eq_add j, add_comm] using l)
  simp [W.bdl_iff.2 (v.subbundle_kernel m α), (W.neutral_iff.2 (v.const_K m d)).1, (W.neutral_iff.2 (v.const_K_zero m)).1, ← this, j.eq_bot, T.K_le]

include W

theorem frequently_layer (m : T ∈ v.frames) (p : 0 < T.width) (f : Lies T.sitesᶜ F) (e : 0 < ε) : ∃ᶠ α : Profile G in thin G, ∀ w η δ H,
    Close (δ * (T.unit * α.mass)) (layer (T.K (α.about v.pt)) (T.K 0) F) H → Presented w η H →
      ∃ H, Close (ε + δ) F H ∧ Presented w (η / (T.unit * α.mass)) H := by
  obtain ⟨ε', e', small⟩ := exists_pos_mul_lt e (2 * Nat.card ι + 1)
  obtain ⟨A, d, a, unseen⟩ := exists_unseen W F p.le e'
  have u := T.unit_pos
  have whole : ∃ᶠ α : Profile G in thin G, ∃ n : ℕ, n * (T.unit * α.mass) = 1 := frequently_iff.2 fun s => by
    obtain ⟨n, ⟨α, m, e⟩, p⟩ := (((tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const u)).eventually
      (exists_thin_mass s)).and (eventually_gt_atTop 0)).exists
    exact ⟨α, m, n, by rw [e, Function.comp]; field_simp⟩
  refine whole.mp ?_
  filter_upwards [close_jets W ((Divisor.Uniform.of_finite (Set.finite_singleton A)).smul 1) m e', tendsto_mass_thin.eventually_le_const p]
    with α c l ⟨n, one⟩ w η δ H h pres
  obtain ⟨B, s, le, b⟩ : ∃ B ∈ Set.image2 (· • ·) (.Iic (1 : ℝ)) {A}, B ≤ A ∧ B.mass + α.mass = T.width := by
    have t : 1 - α.mass / T.width ≤ 1 := sub_le_self _ (div_nonneg α.mass_nonneg p.le)
    refine ⟨_, Set.mem_image2_of_mem t rfl, fun x => mul_le_of_le_one_left (A.nonneg x) (max_le t zero_le_one), ?_⟩
    rw [Divisor.mass_smul, max_eq_left (sub_nonneg.2 ((div_le_one p).2 l)), a]; field_simp; ring
  replace d := d.mono le
  have q := W.neutral_iff.2 (v.const_K m d)
  have r : rk (T.K B) = T.unit * α.mass := by simp [T.rk_K, ← b]
  have k := close_layer (W.bdl_iff.2 (v.subbundle_kernel m α)) (W.neutral_iff.2 (v.const_K_zero m)) (T.K_le _) (T.on_K _) (T.on_K _) f q (T.on_K _)
    (by rw [← T.K_add (v.disjoint_about d α), T.K_eq_bot, ← b]; simp [add_comm]) (W.div_nonneg B) (c B s d b.le)
  obtain ⟨Θ, t, i⟩ := v.rich.exists_graphIso (E := (T.K B).pow (Fin n)) (F := (⊤ : Ω.Sub Unit)) v.const.toClass.bot
    (v.const.toClass.pow (v.const_K m d)) v.const.toClass.bot v.const.top bot_le bot_le (by simpa [r])
  have pres := pres.fibre (presented_sheaf (Bdl.pow (κ := ι) q.1)) 1
  rw [comap_one, sheaf_pow q.1] at pres
  obtain ⟨H, x, y⟩ := exists_of_spectator (W.neutral_iff.2 t) q.1 i (Lies.apart_compl (lies_sheaf (T.on_K _)) f) (k.trans (h.inf (.refl _))) pres
  refine ⟨H, x.mono ?_, y.mono (by rw [Nat.card_fin, eq_inv_of_mul_eq_one_left one, add_zero, inv_mul_eq_div])⟩
  rw [r, Nat.card_fin]
  linear_combination (2 * Nat.card ι * ε' + (rk (sat F) * ddeg (W.div B) - len F ((ideal (W.div B)).pow ι)) + δ) * one + unseen B le + small

theorem exists_close_ideal {E : Divisor G P} (d : v.Div E) (e : 0 < ε) : ∃ I, images ⊤ I ∧ Close ε (ideal (W.div E)) I := by
  obtain ⟨T, m, w, -⟩ := v.exists_frame (E.mass + 1) Set.countable_empty
  obtain ⟨α, h, c, l⟩ := ((frequently_layer W m (by linarith [E.mass_nonneg]) (lies_ideal (W.div E)) (half_pos e)).and_eventually
    ((close_jets W (.of_finite (Set.finite_singleton E)) m (half_pos e)).and (tendsto_mass_thin.eventually_le_const one_pos))).exists
  obtain ⟨η, p⟩ := (images_iff_presented 0).1 ((images ⊤).sup (images_sheaf (X := T.K (α.about v.pt)) trivial) (images_sheaf (X := T.K E) trivial))
  obtain ⟨I, c, p⟩ := h 0 η (ε / 2) _ (by convert (c E rfl d (by linarith)).symm using 1; rw [layer, pow_unit, pow_unit]; ac_rfl) p
  exact ⟨I, (images_iff_presented 0).2 ⟨_, p⟩, c.mono (by simp)⟩

theorem exists_close (F : Ω.Sheaf ι) (e : 0 < ε) : ∃ H, images ⊤ H ∧ Close ε F H := by
  let L : Class (Core.lin Ω) := {
    Mem F := ∀ ε > 0, ∃ H, images ⊤ H ∧ Close ε F H
    top := fun ε e => ⟨⊤, Class.top _, (Close.refl _).mono e.le⟩
    inf := fun h k ε e => let ⟨_, i, c⟩ := h _ (half_pos e); let ⟨_, j, d⟩ := k _ (half_pos e); ⟨_, Class.inf _ i j, (c.inf d).mono (by simp)⟩
    map := fun h ε e => let ⟨_, i, c⟩ := h ε e; ⟨_, Class.map _ i, c.map _⟩
    comap := fun h ε e => let ⟨_, i, c⟩ := h ε e; ⟨_, Class.comap _ i, c.comap _⟩ }
  obtain ⟨κ, _, V, X, f, p, b, rfl⟩ := Core.exists_image F
  refine L.map (L.inf (fun ε e => ⟨_, images_sheaf trivial, (Close.refl _).mono e.le⟩) (L.inter fun k => L.comap fun ε e => ?_)) ε e
  obtain ⟨E, E', d, -, h⟩ := W.exists_div (V k)
  have := W.div_sup E E'
  rw [sup_of_le_left (a := W.div E) (sub_nonneg.1 (h ▸ p k)), show E ⊔ E' = E - E' + E' from Divisor.ext (by simp [max_add]), map_add, ← eq_sub_iff_add_eq, ← h] at this
  exact this ▸ exists_close_ideal W (d.mono tsub_le_self) e

end Maass.Curve.Actual
