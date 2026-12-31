import GaussianModel.FiniteCovers.ApproximateModules.Marginals

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Flag Set Filter

variable {K F : Lin} [Tensor K] [Complete K] [Tensor F] [Complete F] {j : SitedFieldEmbedding K F} {P : Spins} {m : RankOneConstantFlag F} {σ : ℕ → RankOneConstantFlag K} {ε a b c t t' : ℝ}

theorem Hidden.pair_power_le (h : Hidden j ε m) (cl : Closed K) (o : ∀ s, On (P.sites {0}) (m s)) (bd : m.LawSupportedIn (Icc (-t) t'))
    (a0 : 0 < a) (ab : a ≤ b) (ex : ∀ᶠ l in atTop, P.Exchangeable a b l (σ l)) (lt : b / a * ε < c) (d : ℕ) :
    ∀ᶠ l in atTop, Flag.pair (img j.toEmb (σ l)) (P.statePower (m.shift t) d) ≤ (t + c) ^ d := by
  rcases eq_or_ne d 0 with rfl | d0
  · exact ex.mono fun l e => by simp [(Map.isEmb_ofEmb j.toEmb).mean, e.state.mean]
  obtain ⟨c', lt, up⟩ := exists_between lt
  obtain ⟨k, le⟩ := h.paired_le cl o bd a0 ab lt d (sub_pos.2 (pow_lt_pow_left₀ (show t + c' < t + c by gcongr) (h.pos bd a0 ab lt).le d0))
  have wm : IsWeight (m.shift t) := ⟨t' + t, bd.comp _ measurableSet_Icc fun x m => by constructor <;> linarith [m.1, m.2]⟩
  filter_upwards [ex, eventually_ge_atTop (d + k)] with l e big
  simpa [paired, DeFinettiTheory.marginal_range e] using
    (paired_anti e (P.on_statePower wm (fun s => by simpa using o _) d) le_self_add big le_rfl).trans (le e big)

theorem exchangeable_shadow (j : SitedFieldEmbedding K F) {ρ : RankOneConstantFlag F} (s : IsState (P.sites {0}) ρ) (bd : ρ.LawSupportedIn (Icc a b)) (a0 : 0 < a) {l : ℕ} (l0 : 0 < l) :
    P.Exchangeable a b l (shadowOver j (P.statePower ρ l)) := by
  have sc := P.lawSupportedIn_statePower bd a0.le
  have st (l) : IsState (P.sites (Iio l)) (shadowOver j (P.statePower ρ l)) := ⟨shadowOver_on j (sc l) (P.isState_statePower s l).on,
    ⟨b ^ l, (lawSupportedIn_shadowOver j (sc l)).mono (by gcongr; positivity)⟩, by rw [mean_shadowOver j (sc l), (P.isState_statePower s l).mean]⟩
  have b0 : 0 < b := one_pos.trans_le (by simpa [s.mean] using bd.mean_mem.2)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 l0
  have w := P.isWeight_statePower s.bounded l; have w' : IsWeight (img (P.copy l) ρ) := .map s.bounded _
  have r := lawSupportedIn_Icc_iff.1 (bd.map (.ofEmb (P.copy l)))
  refine ⟨st _, ⟨_, pow_pos a0 _, (lawSupportedIn_shadowOver j (sc _)).mono Icc_subset_Ici_self⟩,
    fun π => by rw [← shadowOver_perm j (sc _)]; congr 1; exact P.shuffle_statePower s π,
    l, l.lt_succ_self, _, (show Iio l = Iio (l + 1) \ {l} by grind) ▸ st l, ?_, ?_⟩
  · rw [← shadowOver_smul j (sc l) a0.le]
    refine shadowOver_mono j (DeFinettiTheory.lawSupportedIn_const_smul (sc l) a0.le) (sc _) (times_const w a0 ▸ times_mono w (.const a0.le) w w' le_rfl fun x => ?_)
    simp only [const_apply]; split; exacts [r.1.ge.trans (Flag.antitone _ ‹_›), bot_le]
  · rw [← shadowOver_smul j (sc l) b0.le]
    refine shadowOver_mono j (sc _) (DeFinettiTheory.lawSupportedIn_const_smul (sc l) b0.le) (times_const w b0 ▸ times_mono w w' w (.const b0.le) le_rfl fun x => ?_)
    simp only [const_apply]; split; exacts [le_top, (r.2 x (not_le.1 ‹_›)).le]

end FiniteCoverTheory.ApproximateModules
