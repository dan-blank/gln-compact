import Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Statement
section
open Finset Filter Topology NumberField IsDedekindDomain
namespace DirichletSeriesPositivity

theorem summable_finsupp_prod {P : Type*} (w : P → ℝ) (h0 : ∀ p, 0 ≤ w p) (h1 : ∀ p, w p ≤ 1 / 2)
    (hs : Summable w) : Summable fun e : P →₀ ℕ => e.prod fun p k => w p ^ k := by
  classical
  refine summable_of_sum_le (c := Real.exp (2 * ∑' p, w p))
    (fun e => prod_nonneg fun p _ => pow_nonneg (h0 p) _) fun T => ?_
  let F : Finset P := T.biUnion Finsupp.support
  have hF : ∀ e ∈ T, e.support ⊆ F := fun e he => subset_biUnion_of_mem _ he
  let n : ℕ := T.sup (fun e => F.sup e) + 1
  let r : (P →₀ ℕ) → F → ℕ := fun e p => e p
  have inj : Set.InjOn r T := by
    intro a ha b hb h
    ext p
    by_cases hp : p ∈ F
    · exact congrFun h ⟨p, hp⟩
    · rw [Finsupp.notMem_support_iff.1 fun x => hp (hF a ha x),
        Finsupp.notMem_support_iff.1 fun x => hp (hF b hb x)]
  calc ∑ e ∈ T, e.prod (fun p k => w p ^ k) = ∑ e ∈ T, ∏ p : F, w p ^ r e p := by
        refine sum_congr rfl fun e he => ?_
        rw [Finsupp.prod_of_support_subset _ (hF e he) _ (by simp),
          prod_coe_sort F fun p => w p ^ e p]
    _ = ∑ x ∈ T.image r, ∏ p : F, w p ^ x p := (sum_image (f := fun x => ∏ p : F, w p ^ x p) inj).symm
    _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : F => range n), ∏ p : F, w p ^ x p := by
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
          fun _ _ _ => prod_nonneg fun p _ => pow_nonneg (h0 p) _
        obtain ⟨e, he, rfl⟩ := mem_image.1 hx
        refine Fintype.mem_piFinset.2 fun p => mem_range.2 (Nat.lt_succ_of_le ?_)
        exact (le_sup (f := e) p.2).trans (le_sup (f := fun e : P →₀ ℕ => F.sup e) he)
    _ = ∏ p : F, ∑ k ∈ range n, w p ^ k := (prod_univ_sum _ _).symm
    _ ≤ ∏ p : F, Real.exp (2 * w p) := by
        refine prod_le_prod₀ (fun p _ => sum_nonneg fun _ _ => pow_nonneg (h0 p) _) fun p _ => ?_
        have a := h0 p
        have b := h1 p
        have c := (summable_geometric_of_lt_one a (by linarith)).sum_le_tsum (range n)
          fun _ _ => pow_nonneg a _
        rw [tsum_geometric_of_lt_one a (by linarith)] at c
        refine c.trans (le_trans ?_ (Real.add_one_le_exp _))
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
    _ ≤ _ := by
        rw [← Real.exp_sum, ← mul_sum, sum_coe_sort F w]
        gcongr
        exact hs.sum_le_tsum _ fun p _ => h0 p

variable (K : Type) [Field K] [NumberField K]

theorem ideal_summable_iff {s : ℝ} (hs : 0 < s) :
    (Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)) ↔
      LSeriesSummable (fun n => Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) s := by
  rw [← (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I).summable_iff,
    summable_sigma_of_nonneg fun _ => by simp only [Function.comp]; positivity,
    LSeriesSummable, ← summable_norm_iff (f := LSeries.term _ _)]
  refine (and_iff_right fun n => ?_).trans (summable_congr fun n => ?_)
  · have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := Ideal.finite_setOfPred_absNorm_eq n
    exact Summable.of_finite
  · have : ∀ y : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        ((fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)) ∘
          (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I)) ⟨n, y⟩
          = (n : ℝ) ^ (-s) := fun y => by simp [y.2]
    rw [tsum_congr this, tsum_const, LSeries.norm_term_eq]
    split_ifs with h
    · simp [h, hs.ne']
    · simp [Real.rpow_neg, div_eq_mul_inv]

theorem ideal_summable {s : ℝ} (hs : 1 < s) :
    Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s) := by
  rw [ideal_summable_iff K (by linarith)]
  have := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (Complex.ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))
  obtain ⟨x, h1, h2⟩ := (this.and (Ioo_mem_nhdsGT hs)).exists
  refine LSeriesSummable.of_re_le_re (s := x) (by simpa using h2.2.le) ?_
  by_contra h
  exact h1 (by rw [dedekindZeta, LSeries.eq_zero_of_not_LSeriesSummable _ _ h, mul_zero])

theorem ideal_not_summable :
    ¬ Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-1 : ℝ) := by
  rw [ideal_summable_iff K one_pos, LSeriesSummable, ← summable_norm_iff]
  intro h
  refine Complex.ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K)
    (tendsto_nhds_unique (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) ?_)
  refine Filter.Tendsto.zero_mul_isBoundedUnder_le ?_
    ⟨∑' n, ‖LSeries.term (fun n => Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n})
      (1 : ℝ) n‖, ?_⟩
  · have : Continuous fun s : ℝ => (s : ℂ) - 1 := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  · rw [eventually_map]
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact tsum_of_norm_bounded h.hasSum fun n =>
      LSeries.norm_term_le_of_re_le_re _ (by simpa using le_of_lt hs) n

theorem two_le_norm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have a : Ideal.absNorm v.asIdeal ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot
  have b : Ideal.absNorm v.asIdeal ≠ 1 := by simpa [Ideal.absNorm_eq_one_iff] using v.isPrime.ne_top
  omega

theorem primes_not_summable :
    ¬ Summable fun v : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  intro h
  have S := summable_finsupp_prod _ (fun _ => by positivity) (fun v => by
    rw [one_div]; exact inv_anti₀ two_pos (by exact_mod_cast two_le_norm K v)) h
  have ex : ∀ I : Ideal (𝓞 K), I ≠ 0 →
      ∃ e : HeightOneSpectrum (𝓞 K) →₀ ℕ, e.prod (fun v k => v.asIdeal ^ k) = I := by
    intro I
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ x hx => exact fun _ => ⟨0, by simp [Ideal.isUnit_iff.1 hx]⟩
    | h₃ a p ha hp ih =>
      obtain ⟨e, he⟩ := ih ha
      refine fun _ => ⟨Finsupp.single ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩ 1 + e, ?_⟩
      rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]), he]; simp
  choose! e he using ex
  have S2 := S.comp_injective (i := fun I : ↥({0}ᶜ : Set (Ideal (𝓞 K))) => e I)
    fun a b hab => Subtype.ext (by rw [← he a a.2, ← he b b.2, show e a = e b from hab])
  refine ideal_not_summable K ((Set.finite_singleton 0).summable_compl_iff.1 (S2.congr fun I => ?_))
  simp only [Function.comp, Real.rpow_neg_one]
  conv_rhs => rw [← he I I.2]
  simp [Finsupp.prod]

theorem placesNF : NumberFieldPlacesAdmissible := by
  intro K _ _ S hS
  refine ⟨fun v => by beta_reduce; exact_mod_cast two_le_norm K v.1, fun s hs => ?_, fun h => ?_⟩
  · exact (ideal_summable K hs).comp_injective (i := fun v : ↥Sᶜ => v.1.asIdeal)
      fun a b h => Subtype.ext (HeightOneSpectrum.ext h)
  · exact primes_not_summable K (hS.summable_compl_iff.1 h)

end DirichletSeriesPositivity
end
section
open Finset Filter Topology Complex
open scoped ComplexOrder
namespace DirichletSeriesPositivity

def AbsolutelyMonotoneAt (c : ℂ) (f : ℂ → ℂ) : Prop := AnalyticAt ℂ f c ∧ ∀ n, 0 ≤ iteratedDeriv n f c

theorem AbsolutelyMonotoneAt.deriv {c f} (h : AbsolutelyMonotoneAt c f) : AbsolutelyMonotoneAt c (deriv f) :=
  ⟨h.1.deriv, fun n => by rw [← iteratedDeriv_succ']; exact h.2 _⟩
theorem AbsolutelyMonotoneAt.add {c f g} (hf : AbsolutelyMonotoneAt c f) (hg : AbsolutelyMonotoneAt c g) : AbsolutelyMonotoneAt c (f + g) :=
  ⟨hf.1.add hg.1, fun n => by
    rw [iteratedDeriv_add hf.1.contDiffAt hg.1.contDiffAt]; exact add_nonneg (hf.2 n) (hg.2 n)⟩
theorem AbsolutelyMonotoneAt.mul {c f g} (hf : AbsolutelyMonotoneAt c f) (hg : AbsolutelyMonotoneAt c g) : AbsolutelyMonotoneAt c (f * g) :=
  ⟨hf.1.mul hg.1, fun n => by
    rw [iteratedDeriv_mul hf.1.contDiffAt hg.1.contDiffAt]
    exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf.2 _)) (hg.2 _)⟩

theorem exp_nonneg_of {z : ℂ} (h : 0 ≤ z) : 1 ≤ exp z := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ z = r :=
    ⟨z.re, (Complex.nonneg_iff.1 h).1, eq_re_of_ofReal_le (r := 0) h⟩
  rw [← ofReal_exp]
  exact_mod_cast Real.one_le_exp hr

theorem AbsolutelyMonotoneAt.mul_exp {c g} (hg : AbsolutelyMonotoneAt c g) (n : ℕ) :
    ∀ u, AbsolutelyMonotoneAt c u → 0 ≤ iteratedDeriv n (fun w => u w * exp (g w)) c := by
  induction n with
  | zero => intro u hu; exact mul_nonneg (hu.2 0) (zero_le_one.trans (exp_nonneg_of (hg.2 0)))
  | succ n ih =>
    intro u hu
    rw [iteratedDeriv_succ']
    have : _root_.deriv (fun w => u w * exp (g w))
        =ᶠ[𝓝 c] fun w => (_root_.deriv u + u * _root_.deriv g) w * exp (g w) := by
      filter_upwards [hu.1.eventually_analyticAt, hg.1.eventually_analyticAt] with w a b
      rw [(a.differentiableAt.hasDerivAt.fun_mul b.differentiableAt.hasDerivAt.cexp).deriv]
      simp; ring
    rw [this.iteratedDeriv_eq]
    exact ih _ (hu.deriv.add (hu.mul hg.deriv))

theorem absolutelyMonotoneAt_const (c : ℂ) {a : ℂ} (ha : 0 ≤ a) : AbsolutelyMonotoneAt c (fun _ => a) :=
  ⟨analyticAt_const, fun n => by rw [iteratedDeriv_const]; split_ifs <;> simp [ha]⟩

theorem absolutelyMonotoneAt_mul_exp {c a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) : AbsolutelyMonotoneAt c (fun w => (a : ℂ) * exp (l * w)) := by
  refine (absolutelyMonotoneAt_const c (a := a) (by exact_mod_cast ha)).mul
    (g := fun w => exp (l * w)) ⟨by fun_prop, fun n => ?_⟩
  rw [iteratedDeriv_cexp_const_mul]
  have : 0 ≤ l ^ n * Real.exp (l * c) := by positivity
  beta_reduce
  exact_mod_cast this

variable {I : Type} {a l : I → ℝ}

theorem norm_term_le (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 ≤ l i) {y : ℝ} (i : I) {w : ℂ}
    (hw : w.re ≤ y) : ‖(a i : ℂ) * exp (l i * w)‖ ≤ a i * Real.exp (l i * y) := by
  rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (ha i)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (ha i)
  simpa using mul_le_mul_of_nonneg_left hw (hl i)

theorem diffOn_tsum (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 ≤ l i) {y : ℝ}
    (hs : Summable fun i => a i * Real.exp (l i * y)) :
    DifferentiableOn ℂ (fun w => ∑' i, (a i : ℂ) * exp (l i * w)) {w | w.re < y} :=
  differentiableOn_tsum_of_summable_norm hs (fun i => by fun_prop)
    (isOpen_lt continuous_re continuous_const) fun i _ hw => norm_term_le ha hl i (le_of_lt hw)

theorem absolutelyMonotoneAt_tsum (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 ≤ l i) {y c : ℝ}
    (hs : Summable fun i => a i * Real.exp (l i * y)) (hc : c < y) :
    AbsolutelyMonotoneAt c (fun w => ∑' i, (a i : ℂ) * exp (l i * w)) := by
  have U : IsOpen {w : ℂ | w.re < y} := isOpen_lt continuous_re continuous_const
  have cU : (c : ℂ) ∈ {w : ℂ | w.re < y} := by simpa using hc
  refine ⟨(diffOn_tsum ha hl hs).analyticAt (U.mem_nhds cU), fun n => ?_⟩
  have T : ∀ n, TendstoLocallyUniformlyOn
      (fun F : Finset I => iteratedDeriv n fun w => ∑ i ∈ F, (a i : ℂ) * exp (l i * w))
      (iteratedDeriv n fun w => ∑' i, (a i : ℂ) * exp (l i * w)) atTop {w : ℂ | w.re < y} := by
    intro n
    induction n with
    | zero =>
      have := tendstoUniformlyOn_tsum (s := {w : ℂ | w.re < y}) hs fun i _ hw =>
        norm_term_le ha hl i (le_of_lt hw)
      exact this.tendstoLocallyUniformlyOn
    | succ n ih =>
      simp only [iteratedDeriv_succ]
      refine ih.deriv (Eventually.of_forall fun F => ?_) U
      have : ContDiff ℂ (n + 1 : ℕ) fun w => ∑ i ∈ F, (a i : ℂ) * exp (l i * w) := by fun_prop
      exact (this.differentiable_iteratedDeriv n (by exact_mod_cast n.lt_succ_self)).differentiableOn
  refine ge_of_tendsto' ((T n).tendsto_at cU) fun F => ?_
  have : AbsolutelyMonotoneAt c fun w => ∑ i ∈ F, (a i : ℂ) * exp (l i * w) := by
    classical
    induction F using Finset.induction_on with
    | empty => simpa using absolutelyMonotoneAt_const c le_rfl
    | insert i F hi ih =>
      simp only [sum_insert hi]
      exact (absolutelyMonotoneAt_mul_exp (ha i) (hl i)).add ih
  exact this.2 n

theorem landau_core (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 ≤ l i) {y τ : ℝ} {Z : ℂ → ℂ}
    (hs : Summable fun i => a i * Real.exp (l i * y))
    (hZ : DifferentiableOn ℂ Z {w | w.re < τ})
    (he : ∀ w : ℂ, w.re < y → exp (∑' i, (a i : ℂ) * exp (l i * w)) = Z w) {x : ℝ} (hx : x < τ) :
    Summable fun i => a i * Real.exp (l i * x) := by
  classical
  set c : ℝ := min x y - 1 with hc
  have cy : c < y := by linarith [min_le_right x y]
  have cx : c < x := by linarith [min_le_left x y]
  refine summable_of_sum_le (c := ‖Z x‖) (fun i => mul_nonneg (ha i) (Real.exp_pos _).le) fun F => ?_
  let b : I → ℝ := fun i => if i ∈ F then 0 else a i
  have hb : ∀ i, 0 ≤ b i := fun i => by simp only [b]; split_ifs <;> simp [ha]
  have hba : ∀ i, b i ≤ a i := fun i => by simp only [b]; split_ifs <;> simp [ha]
  have hsb : Summable fun i => b i * Real.exp (l i * y) :=
    hs.of_nonneg_of_le (fun i => mul_nonneg (hb i) (Real.exp_pos _).le)
      fun i => mul_le_mul_of_nonneg_right (hba i) (Real.exp_pos _).le
  have A := absolutelyMonotoneAt_tsum hb hl hsb cy
  let GF : ℂ → ℂ := fun w => ∑ i ∈ F, (a i : ℂ) * exp (l i * w)
  have ev : (fun w => Z w * exp (-GF w) - 1)
      =ᶠ[𝓝 (c : ℂ)] fun w => 1 * exp (∑' i, (b i : ℂ) * exp (l i * w)) - 1 := by
    have U : IsOpen {w : ℂ | w.re < y} := isOpen_lt continuous_re continuous_const
    filter_upwards [U.mem_nhds (show (c : ℂ) ∈ {w : ℂ | w.re < y} by simpa using cy)] with w hw
    rw [← he w hw, ← exp_add, one_mul]
    congr 2
    have sb : Summable fun i => (b i : ℂ) * exp (l i * w) :=
      hsb.of_norm_bounded fun i => norm_term_le hb hl i (le_of_lt hw)
    have h1 : HasSum (fun i => if i ∈ F then (a i : ℂ) * exp (l i * w) else 0) (GF w) := by
      have := hasSum_sum_of_ne_finset_zero (L := .unconditional I) (s := F)
        (f := fun i => if i ∈ F then (a i : ℂ) * exp (l i * w) else 0) (fun i hi => if_neg hi)
      rwa [sum_congr rfl fun i hi => if_pos hi] at this
    have h2 := (h1.add sb.hasSum).tsum_eq
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add', ← h2]
    refine tsum_congr fun i => ?_
    simp only [b]; split_ifs <;> simp
  have D : DifferentiableOn ℂ (fun w => Z w * exp (-GF w) - 1) (Metric.ball (c : ℂ) (τ - c)) := by
    refine ((hZ.mono fun w hw => ?_).mul (by simp only [GF]; fun_prop)).sub_const 1
    have := (abs_re_le_norm (w - c)).trans_lt (by simpa [dist_eq] using hw)
    simp only [sub_re, ofReal_re] at this
    show w.re < τ
    linarith [le_abs_self (w.re - c)]
  have P := D.nonneg_of_iteratedDeriv_nonneg (fun n => by
    rw [ev.iteratedDeriv_eq]
    cases n with
    | zero => simpa using exp_nonneg_of (A.2 0)
    | succ n =>
      have := A.mul_exp (n + 1) _ (absolutelyMonotoneAt_const c zero_le_one)
      rw [iteratedDeriv_succ'] at this ⊢
      convert this using 2
      funext x
      exact deriv_sub_const _)
    (z := x) (by exact_mod_cast cx.le) (by
      rw [Metric.mem_ball, dist_eq, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
      linarith)
  have g : GF x = ((∑ i ∈ F, a i * Real.exp (l i * x) : ℝ) : ℂ) := by simp [GF]
  rw [g, sub_nonneg] at P
  generalize (∑ i ∈ F, a i * Real.exp (l i * x) : ℝ) = S at P
  have h1 : (1 : ℝ) ≤ ‖Z x * exp (-(S : ℂ))‖ :=
    (Complex.le_def.1 P).1.trans (re_le_norm _)
  rw [norm_mul, norm_exp, neg_re, ofReal_re, Real.exp_neg, ← div_eq_mul_inv,
    one_le_div (Real.exp_pos _)] at h1
  linarith [Real.add_one_le_exp S]

end DirichletSeriesPositivity
end
section
open Finset Filter Topology Complex
namespace DirichletSeriesPositivity
variable {P : Type} {q : P → ℝ} {c : P → ℕ → ℝ}

noncomputable def coA (c : P → ℕ → ℝ) (x : P × ℕ) : ℝ := c x.1 (x.2 + 1) / (x.2 + 1)
noncomputable def coL (q : P → ℝ) (x : P × ℕ) : ℝ := (x.2 + 1) * Real.log (q x.1)

theorem logEulerCoefficient_nonneg (hc : ∀ v j, 0 ≤ c v j) (x) : 0 ≤ coA c x := div_nonneg (hc _ _) (by positivity)
theorem logEulerExponent_nonneg (hq : ∀ v, 1 ≤ q v) (x) : 0 ≤ coL q x :=
  mul_nonneg (by positivity) (Real.log_nonneg (hq _))
theorem ser_eq (hq : ∀ v, 1 ≤ q v) (s : ℝ) :
    logEulerSeriesTerm q c s = fun x => coA c x * Real.exp (coL q x * (-s)) := by
  funext x
  rw [logEulerSeriesTerm, Real.rpow_def_of_pos (by linarith [hq x.1]), coA, coL]
  ring_nf
theorem logEulerSeriesTermComplex_eq (hq : ∀ v, 1 ≤ q v) (s : ℂ) :
    logEulerSeriesTermComplex q c s = fun x => (coA c x : ℂ) * exp (coL q x * (-s)) := by
  funext x
  have : 0 < q x.1 := by linarith [hq x.1]
  rw [logEulerSeriesTermComplex, cpow_def_of_ne_zero (by exact_mod_cast this.ne'), ← ofReal_log this.le, coA, coL]
  push_cast
  ring_nf

theorem landauExp : LandauExp := by
  intro P q c Z σ x₀ hq hc hs hZ he s hσ
  rw [ser_eq hq] at hs ⊢
  refine landau_core (logEulerCoefficient_nonneg hc) (logEulerExponent_nonneg hq) (τ := -σ) (Z := fun w => Z (-w)) hs
    (hZ.comp (by fun_prop) fun w hw => ?_) (fun w hw => ?_) (by linarith)
  · have : w.re < -σ := hw
    show σ < (-w).re
    rw [neg_re]; linarith
  · rw [← he (-w) (by rw [neg_re]; linarith), logEulerSeriesTermComplex_eq hq, neg_neg]

theorem ser_mono (hq : ∀ v, 1 ≤ q v) (hc : ∀ v j, 0 ≤ c v j) {s s' : ℝ} (h : s ≤ s')
    (hs : Summable (logEulerSeriesTerm q c s)) : Summable (logEulerSeriesTerm q c s') := by
  rw [ser_eq hq] at hs ⊢
  refine hs.of_nonneg_of_le (fun x => mul_nonneg (logEulerCoefficient_nonneg hc x) (Real.exp_pos _).le) fun x => ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (by linarith) (logEulerExponent_nonneg hq x))) (logEulerCoefficient_nonneg hc x)

end DirichletSeriesPositivity
end
section
open Finset Filter Topology
namespace DirichletSeriesPositivity

theorem Stable.mem {T : Multiset ℂ} (h : Stable T) {α : ℂ} (ha : α ∈ T) :
    (starRingEnd ℂ α)⁻¹ ∈ T := h ▸ Multiset.mem_map_of_mem _ ha

end DirichletSeriesPositivity
end
section
open Finset Filter Topology
namespace DirichletSeriesPositivity

theorem norm_trPow_le (T : Multiset ℂ) (r : ℝ) (j : ℕ) (h : ∀ α ∈ T, ‖α‖ ≤ r) :
    ‖trPow T j‖ ≤ T.card * r ^ j := by
  induction T using Multiset.induction_on with
  | empty => simp [trPow]
  | cons a T ih =>
    have := ih fun α ha => h α (Multiset.mem_cons_of_mem ha)
    have b : ‖a ^ j‖ ≤ r ^ j := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h a (Multiset.mem_cons_self _ _)) _
    simp only [trPow, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at this ⊢
    refine (norm_add_le _ _).trans ?_
    push_cast; linarith

theorem trPow_cons (a : ℂ) (T : Multiset ℂ) (j : ℕ) : trPow (a ::ₘ T) j = a ^ j + trPow T j := by
  simp [trPow]

theorem Stable.two_mul_count {T : Multiset ℂ} (h : Stable T) :
    2 * T.countP (fun α => 1 < ‖α‖) ≤ T.card := by
  have a : T.countP (fun α => 1 < ‖α‖) ≤ T.countP (fun α => ¬ 1 < ‖α‖) := by
    conv_rhs => rw [← h, Multiset.countP_map]
    rw [Multiset.countP_eq_card_filter]
    refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun α ha => ?_)
    rw [norm_inv, Complex.norm_conj, not_lt]
    exact inv_le_one_of_one_le₀ (le_of_lt ha)
  have := Multiset.card_eq_countP_add_countP (fun α : ℂ => 1 < ‖α‖) T
  omega

theorem traceLower5 : TraceLowerBoundRankLeFive := by
  intro T r hc hs hm hr
  obtain ⟨α, ha, rfl⟩ := hm.1
  have h2 := hs.two_mul_count
  obtain ⟨T1, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hr1 : 1 < ‖α‖ := by linarith
  rw [Multiset.countP_cons, if_pos hr1] at h2
  simp only [Multiset.card_cons] at hc h2
  have low : ∀ x y : ℂ, ‖x‖ - ‖y‖ ≤ ‖x + y‖ := fun x y => by
    have := norm_sub_norm_le x (-y)
    rwa [norm_neg, sub_neg_eq_add] at this
  by_cases h0 : T1.countP (fun α => 1 < ‖α‖) = 0
  · have := norm_trPow_le T1 1 1 fun β hβ => not_lt.1 (Multiset.countP_eq_zero.1 h0 β hβ)
    have hc' : (T1.card : ℝ) ≤ 4 := by exact_mod_cast (by omega : T1.card ≤ 4)
    refine le_max_of_le_left ?_
    have b := low α (trPow T1 1)
    rw [trPow_cons, pow_one]
    have c : ‖α‖ / 2 ≤ ‖α + trPow T1 1‖ := by linarith
    nlinarith
  · obtain ⟨β, hb, hβ⟩ := Multiset.countP_pos.1 (Nat.pos_of_ne_zero h0)
    obtain ⟨T2, rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.countP_cons, if_pos hβ] at h2
    simp only [Multiset.card_cons] at hc h2
    have h0 : T2.countP (fun α => 1 < ‖α‖) = 0 := by omega
    have t := fun j => norm_trPow_le T2 1 j
      fun β hβ => not_lt.1 (Multiset.countP_eq_zero.1 h0 β hβ)
    have hc' : (T2.card : ℝ) ≤ 3 := by exact_mod_cast (by omega : T2.card ≤ 3)
    simp only [one_pow, mul_one] at t
    rcases le_total ‖α + β‖ (‖α‖ / 2) with h | h
    · refine le_max_of_le_right ?_
      rw [trPow_cons, trPow_cons, ← add_assoc]
      have b := low (α ^ 2 + β ^ 2) (trPow T2 2)
      have c := low (2 * α ^ 2) ((α + β) * ((α + β) + -(2 * α)))
      have e : 2 * α ^ 2 + (α + β) * ((α + β) + -(2 * α)) = α ^ 2 + β ^ 2 := by ring
      have d := norm_add_le (α + β) (-(2 * α))
      rw [e, norm_mul, norm_mul, norm_pow] at c
      rw [norm_neg, norm_mul] at d
      simp only [Complex.norm_ofNat] at c d
      have f : ‖α + β‖ * ‖α + β + -(2 * α)‖ ≤ (‖α‖ / 2) * (‖α‖ / 2 + 2 * ‖α‖) :=
        mul_le_mul h (by linarith) (norm_nonneg _) (by linarith)
      nlinarith [t 2]
    · refine le_max_of_le_left ?_
      rw [trPow_cons, trPow_cons, ← add_assoc, pow_one, pow_one]
      have b := low (α + β) (trPow T2 1)
      have c : ‖α‖ / 2 - 3 ≤ ‖α + β + trPow T2 1‖ := by linarith [t 1]
      have d : (‖α‖ / 2 - 3) ^ 2 ≤ ‖α + β + trPow T2 1‖ ^ 2 := pow_le_pow_left₀ (by linarith) c 2
      nlinarith

end DirichletSeriesPositivity
end
section
open Finset Filter Topology
namespace DirichletSeriesPositivity
variable {P : Type} {q : P → ℝ}

theorem ser_summable (hq : Places q) {c : P → ℕ → ℝ} {C β s : ℝ} (hc : ∀ v j, 0 ≤ c v j)
    (hC : ∀ v j, c v j ≤ C * (q v ^ β) ^ j) (h1 : Summable fun v => c v 1 * q v ^ (-s))
    (hs : β + 1 / 2 < s) : Summable (logEulerSeriesTerm q c s) := by
  set u := s - β with hu
  have q0 : ∀ v, 0 < q v := fun v => by linarith [hq.1 v]
  have ρ1 : (2 : ℝ) ^ (-u) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have ρ0 : 0 < (2 : ℝ) ^ (-u) := by positivity
  have S := (h1.add ((hq.2.1 (2 * u) (by linarith)).mul_left (|C| / 2 ^ (-u)))).mul_of_nonneg
    (summable_geometric_of_lt_one ρ0.le ρ1)
    (fun v => add_nonneg (mul_nonneg (hc _ _) (Real.rpow_pos_of_pos (q0 v) _).le)
      (mul_nonneg (by positivity) (Real.rpow_pos_of_pos (q0 v) _).le)) (fun k => by positivity)
  refine S.of_nonneg_of_le (fun x => ?_) ?_
  · exact div_nonneg (mul_nonneg (hc _ _) (Real.rpow_pos_of_pos (q0 _) _).le) (by positivity)
  · rintro ⟨v, k⟩
    have := q0 v
    have c1 := hc v 1
    rcases k with _ | k
    · simp only [logEulerSeriesTerm, zero_add, Nat.cast_zero, one_mul, div_one, pow_zero, mul_one]
      exact le_add_of_nonneg_right (by positivity)
    · simp only [logEulerSeriesTerm]
      have a : q v ^ (-u) ≤ 2 ^ (-u) := Real.rpow_le_rpow_of_nonpos two_pos (hq.1 v) (by linarith)
      have b : (q v ^ β) ^ (k + 1 + 1) * q v ^ (-((((k + 1 : ℕ) : ℝ) + 1) * s))
          = q v ^ (-(2 * u)) * (q v ^ (-u)) ^ k := by
        simp only [← Real.rpow_natCast, ← Real.rpow_mul this.le, ← Real.rpow_add this]
        congr 1; push_cast; ring
      calc _ ≤ c v (k + 1 + 1) * q v ^ (-((((k + 1 : ℕ) : ℝ) + 1) * s)) :=
            div_le_self (mul_nonneg (hc _ _) (by positivity)) (by simp; positivity)
        _ ≤ |C| * (q v ^ β) ^ (k + 1 + 1) * q v ^ (-((((k + 1 : ℕ) : ℝ) + 1) * s)) := by
            gcongr
            exact (hC _ _).trans (by gcongr; exact le_abs_self _)
        _ = |C| * (q v ^ (-(2 * u)) * (q v ^ (-u)) ^ k) := by rw [mul_assoc, b]
        _ ≤ |C| * (q v ^ (-(2 * u)) * (2 ^ (-u)) ^ k) := by gcongr
        _ = (|C| / 2 ^ (-u) * q v ^ (-(2 * u))) * (2 ^ (-u)) ^ (k + 1) := by field_simp; ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

theorem ser_first {c : P → ℕ → ℝ} {s : ℝ} (h : Summable (logEulerSeriesTerm q c s)) :
    Summable fun v => c v 1 * q v ^ (-s) := by
  have := h.comp_injective (i := fun v => (v, 0)) (fun _ _ h => (Prod.ext_iff.1 h).1)
  refine this.congr fun v => ?_
  simp [logEulerSeriesTerm]

end DirichletSeriesPositivity
end
