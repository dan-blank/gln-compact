import Functoriality.SmallRank.Analysis.ExponentialPolynomials.Statement
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Complex MeasureTheory Set Filter Topology

structure Strip (G : ℂ → ℂ) (a b K : ℝ) : Prop where
  cont : ContinuousOn G {s | a ≤ s.re ∧ s.re ≤ b}
  diff : DifferentiableOn ℂ G {s | a < s.re ∧ s.re < b}
  bd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖G s‖ * (1 + |s.im|) ^ 2 ≤ K

namespace Strip
variable {G : ℂ → ℂ} {a b K : ℝ}

lemma mono (h : Strip G a b K) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) : Strip G a' b' K :=
  ⟨h.cont.mono fun _ hs => ⟨ha.trans hs.1, hs.2.trans hb⟩,
   h.diff.mono fun _ hs => ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩,
   fun s h1 h2 => h.bd s (ha.trans h1) (h2.trans hb)⟩

lemma bd' (h : Strip G a b K) (x y : ℝ) (h1 : a ≤ x) (h2 : x ≤ b) :
    ‖G (x + y * I)‖ ≤ K * (1 + y ^ 2)⁻¹ := by
  have h3 := h.bd (x + y * I) (by simpa using h1) (by simpa using h2)
  have h4 : (x + y * I : ℂ).im = y := by simp
  rw [h4] at h3
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) h3
  nlinarith [abs_nonneg y, sq_abs y]

lemma line_cont (h : Strip G a b K) {σ : ℝ} (h1 : a ≤ σ) (h2 : σ ≤ b) :
    Continuous fun y : ℝ => G (σ + y * I) :=
  h.cont.comp_continuous (by fun_prop) fun y => by simpa using ⟨h1, h2⟩

lemma line_int (h : Strip G a b K) {σ : ℝ} (h1 : a ≤ σ) (h2 : σ ≤ b) :
    Integrable fun y : ℝ => G (σ + y * I) :=
  (integrable_inv_one_add_sq.const_mul K).mono' (h.line_cont h1 h2).aestronglyMeasurable
    (Eventually.of_forall fun y => h.bd' σ y h1 h2)

lemma horiz (h : Strip G a b K) (hab : a ≤ b) (ε : ℝ) (hε : ε ^ 2 = 1) :
    Tendsto (fun R : ℝ => ∫ x : ℝ in a..b, G (x + (ε * R : ℝ) * I)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => K * (1 + R ^ 2)⁻¹ * |b - a|) atTop (𝓝 (K * 0 * |b - a|)) := by
    refine Tendsto.mul_const _ (Tendsto.const_mul _ ?_)
    exact (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop
  simp only [mul_zero, zero_mul] at h1
  refine squeeze_zero_norm (fun R => ?_) h1
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc_of_le hab] at hx
  have := h.bd' x (ε * R) hx.1.le hx.2
  rwa [mul_pow, hε, one_mul] at this

lemma shift (h : Strip G a b K) (hab : a ≤ b) :
    ∫ y : ℝ, G (a + y * I) = ∫ y : ℝ, G (b + y * I) := by
  have ta := intervalIntegral_tendsto_integral (h.line_int le_rfl hab)
    tendsto_neg_atTop_atBot tendsto_id
  have tb := intervalIntegral_tendsto_integral (h.line_int hab le_rfl)
    tendsto_neg_atTop_atBot tendsto_id
  have t := (((h.horiz hab (-1) (by norm_num)).sub (h.horiz hab 1 (by norm_num))).add
    (tb.const_smul I)).sub (ta.const_smul I)
  have e : ∀ R : ℝ, (∫ x : ℝ in a..b, G (x + (-1 * R : ℝ) * I)) -
      (∫ x : ℝ in a..b, G (x + (1 * R : ℝ) * I)) +
      I • (∫ y : ℝ in (-R)..(id R), G (b + y * I)) -
      I • (∫ y : ℝ in (-R)..(id R), G (a + y * I)) = 0 := by
    intro R
    have := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn G ⟨a, -R⟩ ⟨b, R⟩
      (h.cont.mono fun s hs => by
        have := hs.1; simp only [uIcc_of_le hab] at this; exact this)
      (h.diff.mono fun s hs => by
        have := hs.1; simp only [min_eq_left hab, max_eq_right hab] at this; exact this)
    simpa using this
  simp only [e] at t
  have := tendsto_nhds_unique t tendsto_const_nhds
  simp only [sub_zero, zero_add, smul_eq_mul] at this
  exact (mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp this)).symm

lemma cpow (h : Strip G a b K) {u : ℝ} (hu : 0 < u) :
    Strip (fun s => (u : ℂ) ^ s * G s) a b ((u ^ a + u ^ b) * K) := by
  have hd : Differentiable ℂ fun s : ℂ => (u : ℂ) ^ s :=
    fun s => differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hu.ne'))
  refine ⟨hd.continuous.continuousOn.mul h.cont, hd.differentiableOn.mul h.diff, fun s h1 h2 => ?_⟩
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, mul_assoc]
  refine mul_le_mul ?_ (h.bd s h1 h2) (by positivity) (by positivity)
  rcases le_total 1 u with h3 | h3
  · have := Real.rpow_le_rpow_of_exponent_le h3 h2
    have := Real.rpow_pos_of_pos hu a
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hu h3 h1
    have := Real.rpow_pos_of_pos hu b
    linarith

lemma invM_shift (h : Strip G a b K) {σ : ℝ} (h1 : a ≤ σ) (h2 : σ ≤ b) {u : ℝ} (hu : 0 < u) :
    inverseMellinIntegral b G u = inverseMellinIntegral σ G u := by
  unfold inverseMellinIntegral
  rw [((h.mono h1 le_rfl).cpow hu).shift h2]

lemma invM_bd (h : Strip G a b K) {σ : ℝ} (h1 : a ≤ σ) (h2 : σ ≤ b) :
    ∃ M : ℝ, ∀ u > 0, ‖inverseMellinIntegral b G u‖ ≤ M * u ^ σ := by
  refine ⟨‖(1 / (2 * Real.pi) : ℂ)‖ * ∫ y : ℝ, ‖G (σ + y * I)‖, fun u hu => ?_⟩
  rw [h.invM_shift h1 h2 hu, inverseMellinIntegral, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  rw [← integral_mul_const]
  congr 1; ext y
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp [mul_comm]

end Strip

open scoped FourierTransform

lemma invM_eq (σ : ℝ) (G : ℂ → ℂ) {u : ℝ} (hu : 0 < u) :
    inverseMellinIntegral σ G u = (u : ℂ) ^ (σ : ℂ) *
      𝓕⁻ (fun y : ℝ => G (-(((-σ : ℝ) : ℂ) + 2 * Real.pi * y * I))) (-Real.log u) := by
  have h := mellinInv_eq_fourierInv (-σ) (fun s => G (-s)) hu
  rw [smul_eq_mul] at h
  simp only [ofReal_neg, neg_neg] at h ⊢
  rw [← h, mellinInv, inverseMellinIntegral, ← integral_neg_eq_self]
  simp only [smul_eq_mul, real_smul, ofReal_neg]
  congr 1
  · push_cast; ring
  · congr 1; ext y; congr 2 <;> ring

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Complex MeasureTheory Set Filter Topology Asymptotics
open scoped FourierTransform

lemma mellinIntegrand_eq (c : ℝ → ℂ) (s : ℂ) {u : ℝ} (hu : 0 < u) :
    mellinIntegrand c s u = (u : ℂ) ^ (-s - 1) • c u := by
  have h0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [mellinIntegrand, cpow_sub _ _ h0, cpow_one, smul_eq_mul]; ring

lemma mellinTransform_eq (c : ℝ → ℂ) (s : ℂ) : mellinTransform c s = mellin c (-s) :=
  setIntegral_congr_fun measurableSet_Ioi fun _ hu => mellinIntegrand_eq c s hu

lemma mellinIntegrand_int_iff (c : ℝ → ℂ) (s : ℂ) :
    IntegrableOn (mellinIntegrand c s) (Ioi 0) ↔ MellinConvergent c (-s) :=
  integrableOn_congr_fun (fun _ hu => mellinIntegrand_eq c s hu) measurableSet_Ioi

lemma mellinTransform_congr {c c' : ℝ → ℂ} (h : ∀ u > 0, c u = c' u) : mellinTransform c = mellinTransform c' := by
  ext s
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by simp only [mellinIntegrand, h u hu]

lemma mellin_integrableOn_and_differentiableAt {c : ℝ → ℂ} {a b K K' : ℝ} (hc : ContinuousOn c (Ioi 0))
    (h0 : ∀ u > 0, u ≤ 1 → ‖c u‖ ≤ K * u ^ b) (h1 : ∀ u ≥ 1, ‖c u‖ ≤ K' * u ^ a)
    {s : ℂ} (ha : a < s.re) (hb : s.re < b) :
    IntegrableOn (mellinIntegrand c s) (Ioi 0) ∧ DifferentiableAt ℂ (mellinTransform c) s := by
  have hl : LocallyIntegrableOn c (Ioi 0) := hc.locallyIntegrableOn measurableSet_Ioi
  have ht : c =O[atTop] (· ^ (-(-a))) := by
    refine IsBigO.of_bound K' ?_
    filter_upwards [eventually_ge_atTop 1] with u hu
    rw [neg_neg, Real.norm_of_nonneg (by positivity)]
    exact h1 u hu
  have hz : c =O[𝓝[>] 0] (· ^ (-(-b))) := by
    refine IsBigO.of_bound K ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with u hu
    rw [neg_neg, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
    exact h0 u hu.1 hu.2
  have e1 : (-s).re < -a := by simpa using ha
  have e2 : -b < (-s).re := by simpa using hb
  refine ⟨(mellinIntegrand_int_iff c s).mpr (mellinConvergent_of_isBigO_rpow hl ht e1 hz e2), ?_⟩
  have : mellinTransform c = fun s => mellin c (-s) := funext (mellinTransform_eq c)
  rw [this]
  exact (mellin_differentiableAt_of_isBigO_rpow hl ht e1 hz e2).comp s differentiableAt_id.neg

lemma conv_exp {f : ℝ → ℂ} {σ : ℝ} (hf : MellinConvergent f σ) :
    Integrable fun u : ℝ => Real.exp (-σ * u) • f (Real.exp (-u)) := by
  have d : ∀ x ∈ (univ : Set ℝ),
      HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) univ x :=
    fun x _ ↦ mul_neg_one (Real.exp (-x)) ▸
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt
  have im : (Real.exp ∘ Neg.neg) '' (univ : Set ℝ) = Ioi 0 := by
    rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ,
      Real.range_exp]
  have inj : (univ : Set ℝ).InjOn (Real.exp ∘ Neg.neg) :=
    Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)
  rw [MellinConvergent, ← im, integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ d inj, integrableOn_univ] at hf
  refine hf.congr (Eventually.of_forall fun x => ?_)
  have hp := Real.exp_pos (-x)
  simp only [Function.comp, abs_neg, abs_of_pos hp]
  have : ((Real.exp (-x) : ℝ) : ℂ) ^ ((σ : ℂ) - 1) = ((Real.exp (-x) ^ (σ - 1) : ℝ) : ℂ) := by
    rw [ofReal_cpow hp.le]; push_cast; rfl
  rw [this, ← Real.exp_mul, smul_eq_mul, real_smul, real_smul, ← mul_assoc, ← ofReal_mul,
    ← Real.exp_add]
  congr 3; ring

namespace Strip
variable {G : ℂ → ℂ} {a b K : ℝ}

lemma g_eq (G : ℂ → ℂ) (σ : ℝ) : (fun y : ℝ => G (-(((-σ : ℝ) : ℂ) + 2 * Real.pi * y * I))) =
    fun y : ℝ => G (σ + ((-(2 * Real.pi)) * y : ℝ) * I) := by
  ext y; congr 1; push_cast; ring

lemma g_int (h : Strip G a b K) {σ : ℝ} (h1 : a ≤ σ) (h2 : σ ≤ b) :
    Integrable fun y : ℝ => G (-(((-σ : ℝ) : ℂ) + 2 * Real.pi * y * I)) := by
  rw [g_eq]
  exact (h.line_int h1 h2).comp_mul_left' (by simp [Real.pi_ne_zero])

lemma g_cont (h : Strip G a b K) {σ : ℝ} (h1 : a ≤ σ) (h2 : σ ≤ b) :
    Continuous fun y : ℝ => G (-(((-σ : ℝ) : ℂ) + 2 * Real.pi * y * I)) := by
  rw [g_eq]
  exact (h.line_cont h1 h2).comp (by fun_prop)

lemma invM_cont (h : Strip G a b K) (hab : a ≤ b) : ContinuousOn (inverseMellinIntegral b G) (Ioi 0) := by
  have hF : Continuous (𝓕 (fun y : ℝ => G (-(((-b : ℝ) : ℂ) + 2 * Real.pi * y * I)))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) (h.g_int hab le_rfl)
  refine ContinuousOn.congr ?_ fun u hu => invM_eq b G hu
  refine ContinuousOn.mul (fun u hu => ?_) ?_
  · exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hu))).continuousWithinAt
  · simp only [Real.fourierInv_eq_fourier_neg]
    refine hF.comp_continuousOn ?_
    exact (Real.continuousOn_log.mono fun u hu => ne_of_gt hu).neg.neg

lemma integrableOn_mellinIntegrand_inverseMellin (h : Strip G a b K) {s : ℂ} (h1 : a < s.re) (h2 : s.re < b) :
    IntegrableOn (mellinIntegrand (inverseMellinIntegral b G) s) (Ioi 0) := by
  have hab := (h1.trans h2).le
  obtain ⟨M, hM⟩ := h.invM_bd le_rfl hab
  obtain ⟨M', hM'⟩ := h.invM_bd hab le_rfl
  exact (mellin_integrableOn_and_differentiableAt (h.invM_cont hab) (fun u hu _ => hM' u hu)
    (fun u hu => hM u (one_pos.trans_le hu)) h1 h2).1

lemma mellinTransform_inverse_of_strip (h : Strip G a b K) {s : ℂ} (h1 : a < s.re) (h2 : s.re < b) :
    mellinTransform (inverseMellinIntegral b G) s = G s := by
  have key : (fun v : ℝ => Real.exp (-(-s.re) * v) • inverseMellinIntegral b G (Real.exp (-v))) =
      𝓕⁻ (fun y : ℝ => G (-(((-s.re : ℝ) : ℂ) + 2 * Real.pi * y * I))) := by
    ext v
    have hp := Real.exp_pos (-v)
    rw [h.invM_shift h1.le h2.le hp, invM_eq _ _ hp, Real.log_exp, neg_neg v,
      ← ofReal_cpow hp.le, ← Real.exp_mul, real_smul, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
    simp [mul_comm]
  have hc : MellinConvergent (inverseMellinIntegral b G) ((-s.re : ℝ) : ℂ) := by
    have := (mellinIntegrand_int_iff _ _).mp (h.integrableOn_mellinIntegrand_inverseMellin (s := (s.re : ℂ)) (by simpa using h1)
      (by simpa using h2))
    simpa using this
  have hi := conv_exp hc
  rw [key] at hi
  have hi' : Integrable (𝓕 (fun y : ℝ => G (-(((-s.re : ℝ) : ℂ) + 2 * Real.pi * y * I)))) := by
    have := hi.comp_neg
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using this
  rw [mellinTransform_eq, mellin_eq_fourier, neg_re, key,
    (h.g_cont h1.le h2.le).fourier_fourierInv_eq (h.g_int h1.le h2.le) hi']
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  conv_rhs => rw [← re_add_im s]
  push_cast
  simp only [neg_im, ofReal_neg]
  field_simp
  ring

end Strip
end CellEstimates.ExpPolynomialsAndLatticeHeights
end
