import GaussianModel.SteinbergForms.Frames.Shadows.Stacks
import GaussianModel.SteinbergForms.Frames.FrameInclusion

noncomputable section

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Jets Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Variety Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Cell G} {A B X Y Z : Ω.Sub ι} {N C Q : Ω.Sub Unit} {R : Set Site} {ε σ τ : ℝ}

theorem acts_K_eq_zero (e : S.IsCell E) (m : T ∈ v.frames) (f : S.Fits T α) (i : Margin α E E') : v.acts E (T.K v.pt E') (T.K v.pt α) = 0 := by
  obtain ⟨T', m', c, g, d⟩ := (v.fresh_mem.and <| (v.fresh_fits e.1).and <| (v.fresh_fits f.small).and (v.fresh_disjoint T.countable)).exists
  rw [v.acts_eq m' c (v.dom_K m d α) (v.dom_K m d E').2, excess_eq_zero₂.2, zero_div]
  grw [v.jets_K m' c m d g f, pow_unit, inf_comm, ← T'.K_zero v.pt, S.le_D_sup g f d c _ (by simpa using i), inf_le_left]

theorem le_acts_K (e : S.IsCell E') (m : T ∈ v.frames) (c : S.Fits T E) (f : S.Fits T α) (f' : S.Fits T α.star) (i : Margin α.star E E')
    (l : Y ≤ T.space.pow ι) : α.area * exc Y ((T.K v.pt E).pow ι) ≤ E'.area * v.acts E' Y ((T.K v.pt α).pow ι) := by
  obtain ⟨R, r, s, y⟩ := Site.exists_large ((Site.eventually_subset T.countable).and (eventually_on Y))
  obtain ⟨T', m', e', w, n⟩ := v.exists_fits_off r e.1 ‖T.width‖
  replace w := Width.le_of_norm_le w
  have d := n.mono_right s
  have g := f'.of_width_le e'.mem w
  obtain ⟨Q, q, o, t, u, k⟩ := v.exists_compl_K m' g r n
  have q' : v.dom T (Q.pow ι) := Class.pow _ (v.dom_const q (On.mono o (by simpa)))
  have j := v.jets_jets_le (A := (⊥ : Ω.Sub ι)) m m' (Class.bot _) (Class.bot _) ⟨⟨c, f, f'⟩, ⟨e', f.of_width_le e'.mem w, g⟩, i, d⟩
  have h := v.jets_inf m c (Class.pow _ (v.dom_K m' d.symm α.star)) q'
  rw [v.jets_bot m f, bot_sup_eq] at j
  rw [← Lin.Sub.pow_inf, t, pow_bot, v.jets_bot m c, v.jets_const m c (Class.pow _ q) q'.2] at h
  refine le_of_mul_le_mul_left ?_ T'.unit_pos
  rw [← mul_assoc, ← mul_assoc, ← v.excess_jets_eq_acts m' e' (Class.pow _ (v.dom_K m d α)) (On.compl y n), ← α.area_star, ← k, mul_comm,
    ← excess_inf_pow₃ (On.indep_compl y o) (On.indep_compl (Class.pow _ (On.mono (T.on_K ..) s)) o), excess_inf_of_le₅ inf_le_right, h,
    Frame.mark, excess_inf_of_le₅ (le_sup_of_le_right (le_inf inf_le_right (inf_le_of_left_le l)))]
  grw [← j, excess_inf_of_le₅ (inf_le_of_left_le l), ← u, ← le_sup_right]

variable {v} in
theorem IsJets.into {A B B' : Ω.Sub Unit} (h : v.IsJets E A B) (e : S.IsCell E) (a : v.field A) (h' : v.IsJets E A B') (c : v.const N) (l : A ≤ N)
    (p : 0 < ε) : Into v.const ε (sys N B) (sys N B') := by
  obtain z | z := (exc_nonneg N A).eq_or_lt'
  · have k {B} (h : v.IsJets E A B) := (h.le_const e a c l).antisymm (h.const_le e a c (excess_eq_zero₂.1 z))
    rw [k h, k h']; exact (Into.refl ..).mono p.le
  obtain ⟨f, m, b, n, d⟩ := h.exists_auto e a h' c l (mul_pos p z)
  refine into_sys m n.le ((h.excess_eq_excess_of_const e a c l).trans (h'.excess_eq_excess_of_const e a c l).symm) ?_
  grw [dist_inf_inf, dist_self, zero_add, h.excess_eq_excess_of_const e a c l, ← d, ← f.dist_preimage_le (f.image B), f.preimage_image, f.injective_iff.1 b.1, sup_bot_eq]

end SteinbergForms.Variety.Var
