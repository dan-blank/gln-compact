import ForMathlib.Probability.Edgeworth.Proof.Defs

open MeasureTheory ProbabilityTheory Filter Topology

namespace Science.Edgeworth

lemma continuous_fejerKernel : Continuous fejerKernel := by
  unfold fejerKernel; exact (Real.continuous_sinc.comp (by fun_prop)).pow 2

lemma fejerKernel_nonneg (u : ℝ) : 0 ≤ fejerKernel u := sq_nonneg _

lemma fejerKernel_eq {u : ℝ} (hu : u ≠ 0) : fejerKernel u = 2 * (1 - Real.cos u) / u ^ 2 := by
  unfold fejerKernel
  rw [Real.sinc_of_ne_zero (by simpa using hu)]
  have : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
    have h := Real.cos_two_mul (u / 2)
    have h2 := Real.sin_sq_add_cos_sq (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h
    linarith
  rw [this]; field_simp; ring

lemma integrable_fejerKernel : Integrable fejerKernel := by
  refine (integrable_inv_one_add_sq.const_mul 5).mono' continuous_fejerKernel.aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (fejerKernel_nonneg u), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 : fejerKernel u ≤ 1 := by
    unfold fejerKernel; rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sinc_le_one _
  have h2 : fejerKernel u * u ^ 2 ≤ 4 := by
    by_cases hu : u = 0
    · simp [hu]
    · rw [fejerKernel_eq hu, div_mul_cancel₀ _ (by positivity)]
      linarith [Real.neg_one_le_cos u]
  nlinarith

lemma integral_fejerKernel_pos : 0 < ∫ u, fejerKernel u :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) continuous_fejerKernel integrable_fejerKernel fejerKernel_nonneg
    (by simp [fejerKernel])

lemma fejerKernel_eq_fourier (u : ℝ) :
    (fejerKernel u : ℂ) = ∫ t in (-1 : ℝ)..1, ((1 - |t| : ℝ) : ℂ) * Complex.exp (-(t * u * Complex.I)) := by
  have hc : Continuous fun t : ℝ => ((1 - |t| : ℝ) : ℂ) * Complex.exp (-(t * u * Complex.I)) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ t in (-1 : ℝ)..0, ((1 - |t| : ℝ) : ℂ) * Complex.exp (-(t * u * Complex.I)) =
      ∫ t in (-1 : ℝ)..0, (1 + (t : ℂ)) * Complex.exp (t * (-(u * Complex.I))) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [abs_of_nonpos ht.2]; push_cast; congr 2 <;> ring
  have e2 : ∫ t in (0 : ℝ)..1, ((1 - |t| : ℝ) : ℂ) * Complex.exp (-(t * u * Complex.I)) =
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * Complex.exp (t * (-(u * Complex.I))) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [abs_of_nonneg ht.1]; push_cast; congr 2; ring
  rw [e1, e2]
  by_cases hu : u = 0
  · subst hu
    have a1 : ∫ t in (-1 : ℝ)..0, (1 + (t : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      rw [show (fun t : ℝ => (1 + (t : ℂ))) = fun t : ℝ => ((1 + t : ℝ) : ℂ) by ext; simp,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_add (by simp) (by simp)]
      norm_num
    have a2 : ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      rw [show (fun t : ℝ => (1 - (t : ℂ))) = fun t : ℝ => ((1 - t : ℝ) : ℂ) by ext; simp,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_sub (by simp) (by simp)]
      norm_num
    simp only [fejerKernel, Complex.ofReal_zero, zero_mul, neg_zero, mul_zero, Complex.exp_zero, mul_one,
      a1, a2]
    norm_num
  · set c : ℂ := -(u * Complex.I) with hc'
    have hc0 : c ≠ 0 := by simp [hc', hu]
    have hE : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (t * c)) (Complex.exp (t * c) * c) t :=
      fun t => by
        have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c).cexp
        simpa using this
    have hI : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := fun t =>
      Complex.ofRealCLM.hasDerivAt (x := t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (1 + (t : ℂ)) * Complex.exp (t * c) / c - Complex.exp (t * c) / c ^ 2)
      (fun t _ => by
        convert (((((hI t).const_add 1).mul (hE t)).div_const c).sub ((hE t).div_const (c ^ 2)))
          using 1
        field_simp; ring) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (1 - (t : ℂ)) * Complex.exp (t * c) / c + Complex.exp (t * c) / c ^ 2)
      (fun t _ => by
        convert (((((hI t).const_sub 1).mul (hE t)).div_const c).add ((hE t).div_const (c ^ 2)))
          using 1
        field_simp; ring) (Continuous.intervalIntegrable (by fun_prop) _ _), fejerKernel_eq hu]
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
    have hc2 : c ^ 2 = -(u : ℂ) ^ 2 := by rw [hc']; ring_nf; simp
    push_cast
    rw [Complex.cos, hc2]
    simp only [zero_mul, Complex.exp_zero, one_mul, neg_mul, hc', neg_neg]
    field_simp; ring

end Science.Edgeworth
