import GaussianModel.Ramanujan.Gaussian.Entropy.Probability

noncomputable section
namespace RamanujanBound.Entropy
open Function Real
open scoped BigOperators

variable {Ω Ω' α β κ μ ι : Type*} [Fintype Ω] [Fintype Ω'] {A : ι → Type*} (k : Ω → α) (k' : Ω → β) (c : Ω → κ) (c' : Ω → μ)

theorem ent_nonneg : 0 ≤ ent k := Finset.expect_nonneg fun _ _ => neg_nonneg.2 (logb_nonpos one_lt_two (probability_nonneg _) (probability_le_one _))
@[simp] theorem ent_const (a : α) : ent (fun _ : Ω => a) = 0 := by cases isEmpty_or_nonempty Ω <;> simp [ent]
theorem ent_comm : ent (fun x => (k x, k' x)) = ent fun x => (k' x, k x) := ent_congr (by simp [and_comm])
theorem ent_pair : ent (fun x => (k x, k' x)) = given k k' + ent k' := by simp [given]
@[simp] theorem given_self : given k k = 0 := sub_eq_zero.2 (ent_congr (by simp))
@[simp] theorem given_const (b : β) : given k (fun _ => b) = ent k := by rw [given, ent_const, sub_zero]; exact ent_congr (by simp)

theorem given_pair : given (fun x => (k x, k' x)) c = given k (fun x => (k' x, c x)) + given k' c := by
  simp only [given, sub_add_sub_cancel, sub_left_inj]; exact ent_congr (by simp [and_assoc])

theorem given_eq_expect : given k k' = 𝔼 x, logb 2 (pr (k' · = k' x) / pr fun y => k y = k x ∧ k' y = k' x) := by
  rw [given, ent, ent, ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [logb_div (probability_pos x (by rfl)).ne' (probability_pos x (by simp)).ne']; simp [neg_add_eq_sub]

section
variable {k k' c c'} {N : ℝ}

theorem expect_ratio_le [Nonempty Ω] {w : α → β → ℝ} (p : ∀ a b, 0 ≤ w a b)
    (h : ∀ x, ∃ s : Finset α, ∑ a ∈ s, w a (k' x) ≤ N ∧ ∀ y, k' y = k' x → k y ∈ s) :
    𝔼 x, w (k x) (k' x) * (pr (k' · = k' x) / pr fun y => k y = k x ∧ k' y = k' x) ≤ N := by
  classical
  simp only [mul_div_left_comm (w _ _), probability_mul_eq_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
  obtain ⟨s, l, m⟩ := h x
  refine le_trans ?_ ((sum_probability_mul_eq_expect m fun a => w a (k' x) / pr fun y => k y = a ∧ k' y = k' x).ge.trans (.trans (Finset.sum_le_sum fun a _ => ?_) l))
  · exact Finset.expect_le_expect fun y _ => by by_cases e : k' y = k' x <;> simp [e, eq_comm (a := k' x)]
  · rw [mul_div_left_comm]; exact mul_le_of_le_one_right (p ..) (div_self_le_one _)

theorem given_le_of_weights [Nonempty Ω] (w : α → β → ℝ) (p : ∀ a b, 0 ≤ w a b) (q : ∀ x, 0 < w (k x) (k' x))
    (h : ∀ x, ∃ s : Finset α, ∑ a ∈ s, w a (k' x) ≤ N ∧ ∀ y, k' y = k' x → k y ∈ s) : given k k' + 𝔼 x, logb 2 (w (k x) (k' x)) ≤ logb 2 N := by
  have r x : 0 < pr (k' · = k' x) / pr fun y => k y = k x ∧ k' y = k' x := div_pos (probability_pos x rfl) (probability_pos x ⟨rfl, rfl⟩)
  have jensen {f : Ω → ℝ} (p : ∀ x, 0 < f x) (l : 𝔼 x, f x ≤ N) : 𝔼 x, logb 2 (f x) ≤ logb 2 N := by
    have n := (Finset.expect_pos (fun x _ => p x) Finset.univ_nonempty).trans_le l
    have := Finset.expect_le_expect (s := .univ) fun x _ => log_le_sub_one_of_pos (div_pos (p x) n)
    simp only [log_div (p _).ne' n.ne', Finset.expect_sub_distrib, ← Finset.expect_div, Fintype.expect_const, logb] at this ⊢
    gcongr ?_ / _; linarith [(div_le_one n).2 l]
  simpa only [logb_mul (q _).ne' (r _).ne', Finset.expect_add_distrib, given_eq_expect, add_comm] using
    jensen (fun x => mul_pos (q x) (r x)) (expect_ratio_le p h)

theorem ent_mono (h : k.FactorsThrough k') : ent k ≤ ent k' :=
  Finset.expect_le_expect fun x _ => neg_le_neg (logb_le_logb_of_le one_lt_two (probability_pos x rfl) (probability_mono fun _ e => h e))

theorem given_eq_zero : given k k' = 0 ↔ k.FactorsThrough k' := by
  rw [given, sub_eq_zero]
  refine ⟨fun h x y e => by_contra fun n => h.not_gt ?_, fun h => ent_congr fun x y => by simpa using @h x y⟩
  exact Finset.expect_lt_expect (fun x _ => neg_le_neg (logb_le_logb_of_le one_lt_two (probability_pos x rfl) (probability_mono (by simp))))
    ⟨y, by simp, neg_lt_neg (logb_lt_logb one_lt_two (probability_pos y rfl) (probability_lt_probability (by simp) x (by simp [n]) e))⟩

theorem given_congr (e : ∀ x y, c x = c y → (k x = k y ↔ k' x = k' y)) (f : ∀ x y, c x = c y ↔ c' x = c' y) : given k c = given k' c' := by
  rw [given, given, ent_congr f, sub_left_inj]; exact ent_congr fun x y => by simpa [f] using e x y

theorem given_mono (e : ∀ x y, c x = c y → k' x = k' y → k x = k y) (f : c'.FactorsThrough c) : given k c ≤ given k' c' := by
  classical
  cases isEmpty_or_nonempty Ω; · simp [given, ent]
  have a : given k c ≤ given k' c := sub_le_sub_right (ent_mono fun x y h => by simp_all [e x y]) _
  have b : given k' c = given k' fun x => (c x, c' x) := given_congr (by simp) fun x y => by simpa using @f x y
  have g := given_le_of_weights (k := k') (k' := fun x => (c x, c' x)) (N := 1) (fun a b => pr (fun y => k' y = a ∧ c' y = b.2) / pr (c' · = b.2))
    (fun _ _ => div_nonneg (probability_nonneg _) (probability_nonneg _)) (fun x => div_pos (probability_pos x ⟨rfl, rfl⟩) (probability_pos x rfl))
    fun x => ⟨Finset.univ.image k', by rw [← Finset.sum_div, sum_probability_fibre (by simp)]; exact div_self_le_one _, by simp⟩
  simp only [← inv_div (pr (c' · = _)), logb_inv, Finset.expect_neg_distrib, ← given_eq_expect, logb_one] at g
  linarith
end

theorem given_nonneg : 0 ≤ given k k' := sub_nonneg.2 (ent_mono fun _ _ => congrArg Prod.snd)
theorem given_le_ent : given k k' ≤ ent k := (given_mono (by simp) fun _ _ _ => rfl).trans (given_const k ()).le
theorem ent_pair_le : ent (fun x => (k x, k' x)) ≤ ent k + ent k' := by grw [ent_pair, given_le_ent]
theorem given_triangle : given k c ≤ given k k' + given k' c := by
  refine (given_mono (k' := fun x => (k x, k' x)) (c' := c) (by simp +contextual) fun _ _ => id).trans ?_
  rw [given_pair]; gcongr; exact given_mono (by simp) fun _ _ => congrArg Prod.fst

theorem info_eq : info k k' = ent k + ent k' - ent fun x => (k x, k' x) := by rw [info, given]; ring
theorem info_comm : info k k' = info k' k := by rw [info_eq, info_eq, ent_comm, add_comm]
theorem info_le_add : info k c ≤ info k' c + given k k' := by rw [info_comm, info_comm k', info, info]; linarith [given_triangle c k k']

theorem gap_comm : gap k k' = gap k' k := add_comm ..
theorem gap_triangle : gap k c ≤ gap k k' + gap k' c := by unfold gap; linarith [given_triangle k k' c, given_triangle c k' k]

variable {k k' c c'}

theorem info_mono (e : k.FactorsThrough k') (f : c.FactorsThrough c') : info k c ≤ info k' c' := by
  linarith [info_le_add k k' c, info_le_add c c' k', given_eq_zero.2 e, given_eq_zero.2 f, info_comm c k', info_comm c' k']

theorem ent_le_info (h : c.FactorsThrough k) (h' : c.FactorsThrough k') : ent c ≤ info k k' := le_trans (by simp [info]) (info_mono h h')

theorem Lens.given_rest [Nonempty Ω'] (l : Lens Ω Ω') (k : Ω → α) : given k l.rest = 𝔼 x, ent fun a => k (l.set a x) := by
  classical
  have e x : pr (fun y => k y = k x ∧ l.rest y = l.rest x) = pr (l.rest · = l.rest x) * pr fun a => k (l.set a x) = k x := by
    rw [l.probability_eq_expect_lens, probability_mul_eq_expect]
    refine Finset.expect_congr rfl fun y _ => ?_
    by_cases h : l.rest y = l.rest x
    · simp [h, show ∀ a, l.set a y = l.set a x from congrFun h]
    · simp [h]
  simp only [given_eq_expect, e, fun x => div_mul_cancel_left₀ (probability_pos (E := (l.rest · = l.rest x)) x rfl).ne', logb_inv]
  rw [l.expect_eq]; simp only [ent, set_set]

theorem Lens.info_rest (l : Lens Ω Ω') : info l.get l.rest = 0 := by
  cases isEmpty_or_nonempty Ω; · simp [info_eq, ent]
  have := Nonempty.map l.get ‹_›
  simp [info, l.given_rest, ← l.uniform.ent_eq fun a => a]

theorem ent_pi [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] (k : ∀ i, Ω i → A i) :
    ent (fun (x : ∀ i, Ω i) i => k i (x i)) = ∑ i, ent (k i) := by
  refine .trans ?_ (Finset.sum_congr rfl fun i _ => (Lens.apply (A := Ω) i).uniform _)
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Finset.sum_neg_distrib, ← logb_prod _ _ fun i _ => (probability_pos (x i) (by rfl)).ne', ← probability_pi_eq_prod]; simp [funext_iff]

end RamanujanBound.Entropy
