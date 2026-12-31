import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.DimensionLemmas

namespace SteinbergRankThree.Hodge

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Family

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {κ κ' ω μ f : ℕ → ℝ} {N N' A M Q C : ℕ → Ω.Sub Unit} {R : ℕ → Set Site} {Λ : ℝ}

namespace Family

theorem little_iff_exists (p : ∀ᶠ n in 𝓕.𝒰, 0 < μ n) : 𝓕.Little μ f ↔ ∃ e : ℕ → ℝ, Tendsto e 𝓕.𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝓕.𝒰, f n ≤ e n * μ n := by
  refine ⟨fun h => ⟨fun n => max (f n / μ n) 0, tendsto_order.2 ⟨fun _ l => by simp [l], fun ε e => ?_⟩, p.mono fun _ p => by simp [← div_le_iff₀ p]⟩,
    fun ⟨e, t, h⟩ ε z => ?_⟩
  · filter_upwards [p, h _ (half_pos e)] with n p h using max_lt (((div_le_iff₀ p).2 h).trans_lt (half_lt_self e)) e
  · filter_upwards [p, h, t.eventually_le_const z] with n p h l using by grw [h, l]

variable (𝓕 κ N A) in
noncomputable abbrev portion : ℝ := 𝓕.lim fun n => exc (N n) (A n) / κ n

namespace Sized

variable (s : 𝓕.Sized κ N A)
include s

theorem tendsto_portion : Tendsto (fun n => exc (N n) (A n) / κ n) 𝓕.𝒰 (𝓝 (𝓕.portion κ N A)) :=
  let ⟨_, h⟩ := s.size; 𝓕.tendsto_lim (h.mono fun n h => ⟨div_nonneg (exc_nonneg ..) (s.pos n).le, (div_le_iff₀ (s.pos n)).2 h⟩)

theorem portion_nonneg : 0 ≤ 𝓕.portion κ N A := ge_of_tendsto' s.tendsto_portion fun n => div_nonneg (exc_nonneg ..) (s.pos n).le

theorem little_iff_portion : 𝓕.Little κ (fun n => exc (N n) (A n)) ↔ 𝓕.portion κ N A = 0 := by
  rw [little_iff_exists (.of_forall s.pos)]
  exact ⟨fun ⟨_, t, h⟩ => s.portion_nonneg.antisymm' (le_of_tendsto_of_tendsto s.tendsto_portion t (h.mono fun n => (div_le_iff₀ (s.pos n)).2)),
    fun e => ⟨_, e ▸ s.tendsto_portion, by simp [(s.pos _).ne']⟩⟩

theorem zero_or_over : 𝓕.portion κ N A = 0 ∨ 𝓕.Over fun n => sys (N n) (A n) := s.portion_nonneg.eq_or_lt'.imp_right fun p =>
  (s.tendsto_portion.eventually_const_lt p).mono fun n h => ⟨by simp [s.source], by simp [s.kernel], by simpa [s.pos] using h⟩

end Sized

variable (𝓕) in
instance neBot_bases : 𝓕.bases.NeBot := (frequently_true_iff_neBot _).1 fun h => by
  obtain ⟨k, h, p⟩ := ((eventually_bind.1 h).and 𝓕.slow_width_pos).exists
  have := 𝓕.neBot_pads p
  simpa using h.exists

instance : CountableInterFilter 𝓕.bases :=
  ⟨fun _ c h => mem_bind'.2 (((eventually_countable_ball c).2 fun s m => mem_bind'.1 (h s m)).mono fun _ => (countable_sInter_mem c).2)⟩

variable [Complete Ω]

variable (𝓕) in
structure Constants (κ : ℕ → ℝ) (R : ℕ → Set Site) (Q C : ℕ → Ω.Sub Unit) : Prop extends 𝓕.Sized κ Q C where
  const (n) : V.const (C n)
  on_source (n) : On (R n)ᶜ (Q n)
  on_kernel (n) : On (R n)ᶜ (C n)

namespace Constants

variable (q : 𝓕.Constants κ' R Q C) (s : 𝓕.Sized κ N A) (o : ∀ n, On (R n) (N n) ∧ On (R n) (A n))
include q

omit [Complete Ω] in
theorem zero_or_const : 𝓕.portion κ' Q C = 0 ∨ ∀ᶠ n in 𝓕.𝒰, (sys (Q n) (C n)).Over V.const V.const :=
  q.zero_or_over.imp_right fun x => x.mono fun n x => ⟨x.source, by simp [q.const], x.pos⟩

include o

omit [Complete Ω] in
theorem sys_eq : (fun n => sys ((N ⊓ Q) n) ((A ⊔ C) n)) = (fun n => sys (N n) (A n)) * fun n => sys (Q n) (C n) :=
  funext fun n => (sys_mul (o n).1 (o n).2 (q.on_source n) (q.on_kernel n)).symm

theorem excess_inf_sup_apply_eq_mul (n) : exc ((N ⊓ Q) n) ((A ⊔ C) n) = exc (N n) (A n) * exc (Q n) (C n) := excess_inf_sup_of_on_compl₂ (o n).1 (o n).2 (q.on_source n) (q.on_kernel n)

include s

theorem sized : 𝓕.Sized (κ * κ') (N ⊓ Q) (A ⊔ C) ∧ 𝓕.portion (κ * κ') (N ⊓ Q) (A ⊔ C) = 𝓕.portion κ N A * 𝓕.portion κ' Q C := by
  have t := s.tendsto_portion.mul q.tendsto_portion
  have p (n) := mul_pos (s.pos n) (q.pos n)
  simp only [div_mul_div_comm, ← q.excess_inf_sup_apply_eq_mul o] at t
  exact ⟨⟨p, fun n => V.const.inf (s.source n) (q.source n), fun n => V.field.sup (s.kernel n) (q.kernel n), _,
    (t.eventually_le_const (lt_add_one _)).mono fun n => (div_le_iff₀ (p n)).1⟩, 𝓕.lim_eq t⟩

theorem dimOf_mul : 𝓕.dimOf (κ * κ') (N ⊓ Q) (A ⊔ C) = 𝓕.dimOf κ N A * 𝓕.portion κ' Q C := by
  rw [(q.sized s o).1.dimOf_eq .one, s.dimOf_eq .one, ← portion, ← portion, (q.sized s o).2, q.sys_eq o, mul_one, mul_one, mul_right_comm]
  obtain z | x := s.zero_or_over; · simp only [z, zero_mul]
  obtain z | c := q.zero_or_const; · simp only [z, mul_zero]
  have y : 𝓕.Over fun n => sys (Q n) (C n) := c.mono fun _ c => c.mono le_rfl V.le
  simp only [dim, fun Λ : ℕ => ((covers_mul_const x c).hull_le x (x.mul y) Λ.cast_nonneg).antisymm (hull_le_mul x y Λ.cast_nonneg)]

end Constants

theorem Tempered.const (t : 𝓕.Tempered κ N A) (q : 𝓕.Constants κ' R Q C) (o : ∀ n, On (R n) (N n) ∧ On (R n) (A n)) :
    𝓕.Tempered (κ * κ') (N ⊓ Q) (A ⊔ C) := by
  obtain ⟨s, e⟩ := q.sized t.toSized o
  refine s.tempered fun p => ?_
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (e.symm.trans_ne p.ne')
  have m := t.modest (t.portion_nonneg.lt_of_ne' a)
  exact m.covers (q.sys_eq o ▸ covers_mul_const m.over (q.zero_or_const.resolve_left b)) (s.zero_or_over.resolve_left p.ne')

theorem Filled.const (h : 𝓕.Filled κ ω N A) (s : 𝓕.Sized κ N A) (q : 𝓕.Constants κ' R Q C) (o : ∀ n, On (R n) (N n) ∧ On (R n) (A n)) :
    𝓕.Filled (κ * κ') ω (N ⊓ Q) (A ⊔ C) := by
  rw [Filled, (q.sized s o).1.little_iff_portion, (q.sized s o).2, mul_eq_zero, or_assoc]
  refine h.imp s.little_iff_portion.1 fun ⟨p, Y, b, y, l, e⟩ => q.zero_or_const.imp_right fun c =>
    ⟨p, _, b, y.mul (c.mono fun _ c => c.mono le_rfl V.le), l.mul_const b y c, e.mono fun n e => ⟨?_, e.2⟩⟩
  simpa only [Pi.mul_apply, e.1, mul_assoc] using congrFun (q.sys_eq o) n

theorem Sized.little_mul {a : ℝ} (q : 𝓕.Sized κ' Q C) (p : ∀ n, 0 < μ n) (h : 𝓕.Little μ fun n => f n - a * μ n) :
    𝓕.Little (μ * κ') fun n => f n * exc (Q n) (C n) - a * 𝓕.portion κ' Q C * (μ n * κ' n) := by
  obtain ⟨e, t, h⟩ := (little_iff_exists (.of_forall p)).1 h
  refine (little_iff_exists (.of_forall fun n => mul_pos (p n) (q.pos n))).2
    ⟨_, by simpa using ((t.add_const a).mul q.tendsto_portion).sub_const (a * 𝓕.portion κ' Q C), h.mono fun n h => ?_⟩
  have := q.pos n; have := exc_nonneg (Q n) (C n)
  grw [sub_le_iff_le_add.1 h]; exact le_of_eq (by field_simp)

theorem Relations.mul_const (h : 𝓕.Relations κ ω N A M) (p : ∀ n, 0 < ω n) (s : 𝓕.Sized κ N A) (q : 𝓕.Constants κ' R Q C)
    (o : ∀ n, On (R n) (N n) ∧ On (R n) (A n) ∧ On (R n) (M n)) : 𝓕.Relations (κ * κ') ω (N ⊓ Q) (A ⊔ C) (M ⊔ C) where
  const n := V.const.sup (h.const n) (q.const n)
  null := by
    simpa [fun n => excess_kernel_inf_sup (o n).1 (o n).2.2 (o n).2.1 (q.on_source n) (q.on_kernel n)] using
      q.little_mul (a := 0) s.pos (by simpa using h.null)
  corank := by
    simpa only [q.dimOf_mul s fun n => (o n).imp_right And.left, q.excess_inf_sup_apply_eq_mul fun n => (o n).imp_right And.right, Pi.mul_apply, mul_assoc] using
      q.little_mul (μ := ω * κ) (fun n => mul_pos (p n) (s.pos n)) h.corank

theorem Tight.const (h : 𝓕.Tight κ ω N A M) (p : ∀ n, 0 < ω n) (s : 𝓕.Sized κ N A) (q : 𝓕.Constants κ' R Q C)
    (o : ∀ n, On (R n) (N n) ∧ On (R n) (A n) ∧ On (R n) (M n)) : 𝓕.Tight (κ * κ') ω (N ⊓ Q) (A ⊔ C) (M ⊔ C) := by
  simpa only [Tight, q.dimOf_mul s fun n => (o n).imp_right And.left, q.excess_inf_sup_apply_eq_mul fun n => (o n).imp_right And.right, Pi.mul_apply, mul_assoc, neg_mul,
    neg_sub_neg] using q.little_mul (μ := ω * κ) (f := fun n => -exc (N n) (M n)) (a := -𝓕.dimOf κ N A) (fun n => mul_pos (p n) (s.pos n))
      (by simpa only [Tight, Pi.mul_apply, neg_mul, neg_sub_neg] using h)

theorem Tight.congr (h : 𝓕.Tight κ ω N A M) (_ : 𝓕.Sized κ N A) (c : ∀ n, V.const (C n) ∧ C n ≤ A n ∧ N n ≤ N' n ∧ N' n ≤ N n ⊔ C n) :
    𝓕.Tight κ ω N' A M := by
  have e : 𝓕.dimOf κ N' A = 𝓕.dimOf κ N A := iSup_congr fun Λ => congrArg _root_.Filter.lim <| map_congr <| 𝓕.eventually_over_and_pos.mono fun ⟨n, X, w⟩ ⟨x, p⟩ => by
    obtain ⟨P, B, S, a, b, k, -, o, r, rfl⟩ := Sys.exists_apart₄ X (N n) (A n) (C n) ⊥
    obtain ⟨c, null, lo, hi⟩ := c n
    have l : 0 ≤ w * 𝓕.unit n ^ 2 * Λ := by positivity
    refine congrArg (· / _) (((rawWith_mono l hi).trans ?_).antisymm (rawWith_mono l lo))
    rw [Pi.one_apply, mul_one, rawWith_eq (Class.sup _ a k) b o r, rawWith_eq a b o r, pow_unit, Indep.sup_inf (by sites) (by sites),
      unnormalisedHull_sup_of_le (V.const.inf c (by simpa using x.source)) l (inf_le_of_left_le (le_sup_of_le_left null))]
  exact fun ε p => (h ε p).mono fun n h => by dsimp; grw [e, ← (c n).2.2.1]; exact h

end Family

variable [Complete Ω]

end SteinbergRankThree.Hodge
