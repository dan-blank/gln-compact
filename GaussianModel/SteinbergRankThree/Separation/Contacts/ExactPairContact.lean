import GaussianModel.SteinbergRankThree.Separation.Contacts.ApproximateKernels

namespace SteinbergRankThree.Surface.Var.Pair
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology Contact RankTwoForms RankTwoForms.ValuedField
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {R : S.Laws} {T : Frame Ω G P} {χ ψ A : Profile G} {θ : ℝ} {u : G} {p : v.Pair}

def Touches (p : v.Pair) (u : G) : Prop := ∀ W ∈ 𝓝 u, ∀ δ > 0, ∃ χ : Profile G, tsupport χ ⊆ W ∧ χ.peak ≤ δ ∧ ∃ θ > 0, p.Vanishes χ θ

def Shares (p : v.Pair) (T : Frame Ω G P) (ψ : Profile G) : Prop := excMod 1 (p.x (T.K v.pt ψ)) (p.y (T.K v.pt ψ)) ≤ T.unit * ψ.area / 2

namespace Touches

theorem mem (h : p.Touches u) (m : u ∈ R.V) (k : p.Vanishes χ θ) (t : 0 < θ) (s : tsupport χ ⊆ R.V) : u ∈ tsupport χ := by_contra fun n => by
  obtain ⟨ψ, l, -, _, q, h⟩ := h _ ((R.isOpen.sdiff (isClosed_tsupport χ)).mem_nhds ⟨m, n⟩) 1 one_pos
  exact h.not_disjoint k (fun _ a => (l a).1) s q t (Set.disjoint_left.2 fun _ a => (l a).2)

theorem translate [IsRich Ω] (h : p.Touches u) (g : G) : (p.translate (g * u) g).Touches 1 := fun W n δ d => by
  obtain ⟨χ, s, l, θ, t, k⟩ := h ((fun w => g * w * (g * u)⁻¹) ⁻¹' (W ∩ S.nhd)) (ContinuousAt.preimage_mem_nhds (by fun_prop) (by simp [n, S.nhd_mem])) δ d
  have : tsupport ((g • χ).about (g * u)⁻¹) ⊆ W ∩ S.nhd := fun w m => by
    rw [tsupport_about_eq, tsupport_translate_eq] at m; simpa [mul_assoc] using s m
  exact ⟨_, fun _ m => (this m).1, by simpa, θ, t, k.translate _ _ fun _ m => (this m).2⟩

theorem red_le (h : p.Touches 1) (m : T ∈ v.frames) (f : R.Fits T A) : red (p.x (T.K v.pt A)) ≤ red (p.y (T.K v.pt A)) := by
  obtain rfl | n := eq_or_ne A 0
  · rw [T.K_zero, p.const (v.const_space m)]
  have pos := mul_pos T.unit_pos (area_pos.2 n)
  refine excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε e => ?_))
  obtain ⟨η, q, W, w, k⟩ := exists_near v R n (div_pos e pos)
  obtain ⟨χ, s, l, θ, t, h⟩ := h W w η q
  exact (red_le_excMod _ _ t).trans (by simpa [div_mul_cancel₀ _ pos.ne'] using k 1 one_pos T m (by simpa) h t s (by simpa))

theorem red_act_le [IsRich Ω] {X C} (h : p.Touches u) (l : 9 * R.C ≤ C) : X ∈ v.slim R.V C → red (p.x (v.act u X)) ≤ red (p.y X) := by
  rintro ⟨T, m, g, A, s, w, rfl⟩
  have f : R.Fits T A := ⟨s, (mul_le_mul_of_nonneg_right l A.peak_nonneg).trans w⟩
  simpa only [act_K_smul _ _ m, v.act_K _ m] using (h.translate g).red_le m f

end Touches

variable (m : T ∈ v.frames) (f : R.Fits T ψ)
include m f

variable (n : ψ ≠ 0)
include n

theorem eventually_of_shares {I : Type*} {l : Filter I} {Q : I → v.Pair → Prop} (h : ∀ u ∈ (tsupport ψ)⁻¹ * tsupport ψ, ∃ F : Profile G,
    tsupport F ⊆ R.V ∧ 0 < F u ∧ ∀ θ > 0, ∀ᶠ i in l, ∀ p : v.Pair, p.Vanishes F θ → Q i p) : ∀ᶠ i in l, ∀ p : v.Pair, p.Shares T ψ → Q i p := by
  let M : AddSubmonoid (Profile G) := {
    carrier := {A | ∃ F : Profile G, tsupport F ⊆ R.V ∧ A.Inside F ∧ ∀ θ > 0, ∀ᶠ i in l, ∀ p : v.Pair, p.Vanishes F θ → Q i p}
    zero_mem' := ⟨0, (f.mono zero_le).small, ⟨1, one_pos, zero_le⟩, fun θ t => .of_forall fun _ _ k => (k.ne_zero R t rfl).elim⟩
    add_mem' := fun ⟨F, s, i, h⟩ ⟨F', s', i', h'⟩ => by
      obtain ⟨δ, d, i⟩ := i.exists_between; obtain ⟨δ', d', i'⟩ := i'.exists_between
      have small : tsupport (F.lower δ + F'.lower δ' : Profile G) ⊆ R.V := (tsupport_add_eq ..).trans_subset
        (Set.union_subset ((tsupport_subset (lower_le_self F δ)).trans s) ((tsupport_subset (lower_le_self F' δ')).trans s'))
      refine ⟨_, small, ?_, fun θ t => ?_⟩
      · obtain ⟨a, x, j⟩ := inside_iff.1 i; obtain ⟨b, y, k⟩ := inside_iff.1 i'
        refine inside_iff.2 ⟨min a b, lt_min x y, fun g => ?_⟩
        have := j g; have := k g; have := le_def.1 i.le g; have := le_def.1 i'.le g
        simp only [Divisor.add_apply]; grind only [= min_def]
      filter_upwards [h _ (half_pos t), h' _ (half_pos t)] with i h h' p k
      refine (k.or s s' small fun u a => ?_).elim (h p) (h' p)
      rw [Divisor.add_apply]
      obtain a | a := tsupport_add_eq (F.lower δ) _ ▸ a
      exacts [by linarith [lower_eq d.le a, le_def.1 (lower_le_self F' δ') u], by linarith [lower_eq d'.le a, le_def.1 (lower_le_self F δ) u]] }
  suffices ∃ A ∈ M, ∀ u ∈ (tsupport ψ)⁻¹ * tsupport ψ, 4 * ψ.peak < A u by
    obtain ⟨A, ⟨F, s, i, h⟩, k⟩ := this
    exact (h (1 / 4) (by simp)).mono fun _ h p e =>
      h p (p.vanishes_of_share m f.wide f.small f.small s le_rfl le_rfl n (fun u a => (k u a).trans_le (i.le u)) one_pos e)
  refine (ψ.hasCompactSupport.isCompact.inv.mul ψ.hasCompactSupport).induction_on (p := fun K => ∃ A ∈ M, ∀ u ∈ K, 4 * ψ.peak < A u)
    ⟨0, M.zero_mem, by simp⟩ (fun _ _ l ⟨A, a, k⟩ => ⟨A, a, fun u b => k u (l b)⟩) (fun _ _ ⟨A, a, j⟩ ⟨B, b, k⟩ => ⟨_, M.add_mem a b, fun u c =>
      c.elim (fun c => lt_add_of_lt_of_nonneg (j u c) (B.nonneg u)) fun c => lt_add_of_nonneg_of_lt (A.nonneg u) (k u c)⟩) fun u a => ?_
  obtain ⟨F, s, pos, h⟩ := h u a
  obtain ⟨N, k⟩ := exists_lt_nsmul (half_pos pos) (4 * ψ.peak)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (((N • F.lower (F u / 2)).continuous.tendsto u).eventually_const_lt (k.trans_le ?_)),
    _, M.nsmul_mem ⟨F, s, inside_lower F (half_pos pos), h⟩ N, fun _ => id⟩
  exact nsmul_le_nsmul_right (le_trans (by linarith) (le_lower (A := F) (half_pos pos).le u)) N

variable (small : (tsupport ψ)⁻¹ * tsupport ψ ⊆ R.V)
include small

theorem exists_touches (h : p.Shares T ψ) : ∃ u ∈ (tsupport ψ)⁻¹ * tsupport ψ, p.Touches u := by
  by_contra! k
  refine (eventually_of_shares m f n (l := (⊤ : Filter Unit)) (Q := fun _ q => q ≠ p) fun u a => ?_).exists.elim fun _ k => k p h rfl
  have := k u a; unfold Touches at this; push Not at this
  obtain ⟨W, w, δ, d, k⟩ := this
  obtain ⟨χ, s, one⟩ := exists_bump isCompact_singleton (R.isOpen.inter isOpen_interior) (Set.singleton_subset_iff.2 ⟨small a, mem_interior_iff_mem_nhds.2 w⟩) 0
  obtain ⟨c, pos, l⟩ := exists_pos_mul_lt d χ.peak
  replace s := (tsupport_smul_subset c χ).trans s
  exact ⟨c • χ, fun _ z => (s z).1, by simp [pos, one], fun θ t => .of_forall fun _ q z e =>
    k _ (fun _ z => interior_subset (s z).2) (by simpa [pos.le, mul_comm] using l.le) θ t (e ▸ z)⟩

end SteinbergRankThree.Surface.Var.Pair
