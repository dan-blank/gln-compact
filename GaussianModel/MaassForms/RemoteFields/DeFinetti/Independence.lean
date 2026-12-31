import GaussianModel.MaassForms.RemoteFields.DeFinetti.FlatPoints
import GaussianModel.Foundations.Nullstellensatz.DeFinetti.Limit

noncomputable section
namespace Maass.Remote.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.DeFinettiTheory GaussianFoundations.Flag Finset MeasureTheory

variable {K L : Lin} [Tensor K] [Tensor L] {e : SitedFieldEmbedding K L} {P : Shape} {M : Model P L} {j : ℕ}

theorem isFace_max {Z : Set (Model P L)} (h : IsFace Model.cut Z) {f a} (r : Rising f) (l : ∀ M ∈ Z, f M ≤ a) : IsFace Model.cut (Z ∩ {M | a ≤ f M}) := by
  refine ⟨h.closed.inter (isClosed_le continuous_const r.1), ?_⟩
  rintro M _ _ _ ⟨c, rfl, rfl, rfl⟩ ⟨m, (k : a ≤ _)⟩
  obtain ⟨x, y⟩ := h.mem ⟨c, rfl, rfl, rfl⟩ m
  have := k.trans (r.le c); have p := c.pos false; rw [Fintype.sum_bool] at this; rw [c.w_false] at this p
  refine ⟨⟨x, show a ≤ _ from ?_⟩, y, show a ≤ _ from ?_⟩ <;> nlinarith [c.pos true, l _ x, l _ y]

theorem zero_le_const (h : P.hi (some 0) = 1) (M : Model P L) : M.y (some 0) ≤ const 1 := fun t => by
  dsimp only; rw [const_apply]; split_ifs with l; exacts [le_top, ((lawSupportedIn_Icc_iff.1 (M.modelLawSupportedInIcc _)).2 t (by simpa [h] using l)).le]

variable (M j) in
def IsPower : Prop := M.y (some j) = P.statePower (M.y (some 1)) j

variable {ν : Law (Model P L)} (hi : P.hi (some 0) = 1) (mean : ∀ o, ν.mean (fun M => (M.y o).mean) = 1) (k : ∀ j, 0 ≤ ν.mean (key j))
include mean

theorem law_add {f} (c : Continuous f) (x : ℝ) (o) : ν.mean (fun M => f M + x * (M.y o).mean) = ν.mean f + x := by
  refine (integral_add (ν.integrable c) ((ν.integrable (Rising.mean (.var o)).1).const_mul x)).trans (congrArg _ ?_)
  rw [integral_const_mul]; exact (congrArg _ (mean o)).trans (mul_one x)

include hi

theorem law_zero (t) : (ν.p t).y (some 0) = const 1 := eq_of_le_of_mean_le (zero_le_const hi _) (le_trans (by simp)
  (ν.eq_of_le (Rising.mean (.var (some 0))).1 (fun t => by simpa using mean_mono (zero_le_const hi (ν.p t))) (mean _).ge t).ge)

include k

theorem law_isModule (t) : (ν.p t).norm.IsModule := by
  have m t : ((ν.p t).y (some 1)).mean = 1 :=
    ν.eq_of_le (Rising.mean (.var (some 1))).1 (fun t => by simpa using (ν.p t).thin ⊤ (Class.top _)) (mean _).ge t
  have c := (Rising.pair (P := P) (K := L) (.var (some 1)) (.copy (P.move (.swap 0 1)) (.var (some 1)))).1
  refine Model.isModule_norm _ (m t) (ν.eq_of_le c (fun t => ?_) (((le_add_of_nonneg_left (k 1)).trans (law_add mean (rising_key 1).1 1 (some 2)).ge).trans
    (integral_mono (ν.integrable ((rising_key 1).add ((Rising.mean (.var (some 2))).mul zero_le_one)).1) (ν.integrable c) fun t => ?_)) t).ge
  · refine ((integrates_pair ..).le (integrates_mean _) fun s => ?_).trans (m t).le
    simpa [m t] using (ν.p t).thin _ (P.on_compl (P.on_copy ((ν.p t).on_one s) 1))
  have p := (ν.p t).pos (some 1)
  have p' := p.map (.ofEmb (P.copy 1))
  have g := ((p.times p').gibbs ((ν.p t).pos (some 2))).1
  have e : img (perm (P.move (.swap 1 1))) ((ν.p t).y (some 1)) = (ν.p t).y (some 1) := GaussianFoundations.Flag.ext fun _ => by simp [← Equiv.Perm.one_def]
  rw [mean_times p.isWeight p'.isWeight] at g
  simp only [key, sum_range_succ, sum_range_zero, law_zero hi mean, entropy_one, e, FlagTerm.eval, Nat.cast_one, Nat.reduceAdd]
  linarith [p.cross_add_le p' ((ν.p t).y (some 2))]

end Maass.Remote.DeFinettiTheory
