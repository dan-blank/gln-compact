import GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import GaussianModel.Foundations.Existence.Flags.FiniteSums
import GaussianModel.Foundations.Flag.TriangleInequality

noncomputable section
namespace RankTwoForms.Planes.Shadow
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Nullstellensatz Lin.Sub Set MeasureTheory Filter Topology

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {P : α → Prop} {d d' : α → ℝ} {x y : GaussianFoundations.Flag α}

theorem integrates_Ioc {a b : ℝ} (l : a ≤ b) (c : ℝ) : Integrates ((Ioc a b).indicator fun _ => c) ((b - a) * c) :=
  ⟨(integrable_indicator_iff measurableSet_Ioc).2 (by simp), by simp [integral_indicator, l]⟩

variable [CompleteSpace α]

def total (X : ℕ → α) : ℕ → GaussianFoundations.Flag α
  | 0 => 0
  | k + 1 => total X k + ind (X k)

theorem total_apply (X : ℕ → α) (k t) : total X k t = sorted X k ⌈t⌉₊ := by
  induction k generalizing t with
  | zero => simp only [total, Flag.zero_apply, ← Nat.ceil_eq_zero]; cases ⌈t⌉₊ <;> simp
  | succ m ih => rw [total, Existence.Flags.add_ind_apply, ih, ih, Nat.ceil_sub_one]; cases ⌈t⌉₊ <;> simp [sorted]

theorem in_total {X : ℕ → α} (p : IsLat P) (h : ∀ i, P (X i)) (k) : (total X k).In P := fun t =>
  total_apply X k t ▸ sorted_induction P p.top p.bot p.sup p.inf (fun i _ => h i) _

theorem integrates_total (X : ℕ → α) (k) (f : α → ℝ) (b : f ⊥ = 0) :
    Integrates (fun t => f (total X k t) - if t ≤ 0 then f ⊤ else 0) (∑ r ∈ .range k, f (sorted X k (r + 1))) := by
  refine (Integrates.sum (.range k) fun r : ℕ => integrates_Ioc (lt_add_one (r : ℝ)).le (f (sorted X k (r + 1)))).congr (fun t => ?_) (by simp)
  have (r : ℕ) : t ∈ Ioc (r : ℝ) (r + 1) ↔ ⌈t⌉₊ = r + 1 := by simp [Nat.ceil_eq_iff]
  simp only [indicator_apply, this, total_apply, ← Nat.ceil_eq_zero]
  cases ⌈t⌉₊ with
  | zero => simp
  | succ n => simpa using fun l => by rw [sorted_eq_bot X (Nat.lt_succ_of_le l), b]

theorem tendsto_total {X : ℕ → α} (a : ∀ k, pair (ind (X k)) (total X k) ≤ pair x (total X k)) (b : ∀ k, pair (ind (X k)) x = ‖x‖ ^ 2) :
    Tendsto (fun k : ℕ => (k : ℝ)⁻¹ • total X k) atTop (𝓝 x) := by
  have key (k : ℕ) : ‖total X k‖ ^ 2 - 2 * k * pair (total X k) x + k ^ 2 * ‖x‖ ^ 2 ≤ k * rk (⊤ : α) := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      have c := mul_le_mul_of_nonneg_left (le_pair_add_left (total X k) (ind (X k)) x) (k + 1).cast_nonneg
      have a := a k
      rw [Flag.pair_comm, Flag.pair_comm x] at a; rw [b] at c
      rw [total, Flag.norm_add_sq, norm_ind, Real.sq_sqrt (rk_nonneg _)]
      push_cast at c ⊢; nlinarith [rk_le_top (X k), sq_nonneg ‖x‖]
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (by simpa only [Real.sqrt_zero, mul_zero] using ((tendsto_const_div_atTop_nhds_zero_nat (rk (⊤ : α))).const_mul (rk (⊤ : α))).sqrt))
  filter_upwards [eventually_gt_atTop 0] with k p
  refine Real.le_sqrt_of_sq_le ((dist_sq_le ..).trans (mul_le_mul_of_nonneg_left ?_ (rk_nonneg _)))
  rw [d2_sq, Flag.norm_smul _ (by positivity), pair_smul_left _ _ (by positivity)]
  convert div_le_div_of_nonneg_right (key k) (sq_nonneg (k : ℝ)) using 1 <;> field_simp

end

variable {L : Lin} [Sited L] [Complete L] {ι : Type} [Finite ι] {S R : Set Site} {I : L.Sub ι}

theorem exists_tendsto_shadow (c : S.Countable) (c' : R.Countable) (d : Disjoint S R) (I : L.Sub ι) : ∃ g : ℕ → Equiv.Perm Site,
    (∀ i, ∀ s ∈ S, g i s = s) ∧ (∀ i, On Rᶜ (perm (g i) I)) ∧
      Tendsto (fun k : ℕ => (k : ℝ)⁻¹ • total (fun i => perm (g i) I) k) atTop (𝓝 (shadow S (ind I))) := by
  obtain ⟨J, j, dj, o⟩ := exists_on_union S I
  obtain ⟨g, h, r⟩ := exists_copies ℕ c j c' dj
  have on (i) := On.copy o (h.fix i)
  have s (k) := (shadow_spec (Shadow.lawSupportedIn_ind (perm (g k) I)) ((isLat_class _).ind (on k)) S).1
  have e (k) : shadow S (ind (perm (g k) I)) = shadow S (ind I) := by
    have := shadow_perm (Shadow.lawSupportedIn_ind I) (g k) S
    rw [Site.image_of_fix (h.fix k), Nullstellensatz.img, map_ind] at this
    exact this.trans (GaussianFoundations.Flag.ext fun t => On.fixed (shadow_on (Shadow.lawSupportedIn_ind I) S t) (h.fix k))
  simp only [e] at s
  refine ⟨g, h.fix, fun i => On.compl (on i) (d.symm.union_right (r i)), tendsto_total (fun k => (s k).pair_le fun t => ?_) fun k => (s k).pair_self⟩
  rw [total_apply]
  refine sorted_induction (On _ ·) (On _).top (On _).bot (On _).sup (On _).inf (fun i l => On.mono (on i) (union_subset_union_right _ ?_)) _
  exact ((h.shared i).union_left (h.pairwise l.ne')).subset_compl_left

end RankTwoForms.Planes.Shadow
