module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.Statement
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Reduction.ThetaConstantBounds
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.ThetaConstantSmooth

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex Filter

variable {g : ℕ}

private def zDerivative (x : Fin g → ℝ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, (2 * Real.pi * I * (x j : ℂ)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j

private lemma zDerivative_apply (x : Fin g → ℝ) (z : Fin g → ℂ) :
    zDerivative x z = 2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ z) := by
  simp only [zDerivative, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma norm_zDerivative_le (x : Fin g → ℝ) :
    ‖zDerivative x‖ ≤ 2 * Real.pi * ∑ j, |x j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  simp only [zDerivative, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_two, mul_one]
  have h1 := norm_le_pi_norm z j
  have h2 := Real.pi_pos
  have h3 := abs_nonneg (x j)
  calc 2 * Real.pi * |x j| * ‖z j‖ ≤ 2 * Real.pi * |x j| * ‖z‖ := by gcongr
    _ = _ := by ring

private def jointDerivative (x : Fin g → ℝ) :
    (SiegelIndex g → ℂ) × (Fin g → ℂ) →L[ℂ] ℂ :=
  (AbcNumberFields.ThetaHeights.chartDerivative x).comp (ContinuousLinearMap.fst ℂ _ _) +
    (zDerivative x).comp (ContinuousLinearMap.snd ℂ _ _)

private lemma jointDerivative_apply (x : Fin g → ℝ) (p : (SiegelIndex g → ℂ) × (Fin g → ℂ)) :
    jointDerivative x p = AbcNumberFields.ThetaHeights.chartDerivative x p.1 + zDerivative x p.2 := rfl

private lemma norm_jointDerivative_le (x : Fin g → ℝ) :
    ‖jointDerivative x‖ ≤
      ((Fintype.card (SiegelIndex g) : ℝ) * (2 * Real.pi) + 2 * Real.pi) *
        (1 + (∑ j, |x j|) ^ 2) := by
  have hS : 0 ≤ ∑ j, |x j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 := AbcNumberFields.ThetaHeights.norm_chartDerivative_le x
  have h2 := norm_zDerivative_le x
  have hsum : ‖jointDerivative x‖ ≤ ‖AbcNumberFields.ThetaHeights.chartDerivative x‖ + ‖zDerivative x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
    rw [jointDerivative_apply, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((AbcNumberFields.ThetaHeights.chartDerivative x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))
    · exact ((zDerivative x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _))
  have hpi := Real.pi_pos
  have hcard : (0 : ℝ) ≤ (Fintype.card (SiegelIndex g) : ℝ) := Nat.cast_nonneg _
  have hle : ∑ j, |x j| ≤ 1 + (∑ j, |x j|) ^ 2 := by nlinarith [sq_nonneg (∑ j, |x j| - 1)]
  nlinarith [mul_nonneg hcard hpi.le, mul_le_mul_of_nonneg_left hle hpi.le]

private def jointTerm (M : ℕ) (c : Characteristic g M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → ℤ) (p : (SiegelIndex g → ℂ) × (Fin g → ℂ)) : ℂ :=
  cexp (AbcNumberFields.ThetaHeights.thetaExponent M c (siegelChart τ p.1) n + zDerivative (shiftVec M c.1 n) p.2)

private lemma thetaFunction_eq_tsum (M : ℕ) (c : Characteristic g M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (p : (SiegelIndex g → ℂ) × (Fin g → ℂ)) :
    thetaFunction M (siegelChart τ p.1) p.2 c = ∑' n, jointTerm M c τ n p := by
  refine tsum_congr fun n => ?_
  have hu : (fun j => (shiftVec M c.1 n j : ℂ)) =
      fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M := by
    funext j
    simp [shiftVec]
  have hb : (fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ)) = fun j => ((c.2 j : ℕ) : ℂ) / M := by
    funext j
    push_cast
    rfl
  simp only [jointTerm, AbcNumberFields.ThetaHeights.thetaExponent, zDerivative_apply, hu, hb]
  rw [show (fun j => p.2 j + ((c.2 j : ℕ) : ℂ) / M) =
    p.2 + fun j => ((c.2 j : ℕ) : ℂ) / M from rfl, dotProduct_add]
  congr 1
  ring

private lemma hasFDerivAt_jointTerm (M : ℕ) (c : Characteristic g M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) (p : (SiegelIndex g → ℂ) × (Fin g → ℂ)) :
    HasFDerivAt (jointTerm M c τ n)
      (jointTerm M c τ n p • jointDerivative (shiftVec M c.1 n)) p := by
  have h : jointTerm M c τ n = fun q =>
      cexp (AbcNumberFields.ThetaHeights.thetaExponent M c τ n + jointDerivative (shiftVec M c.1 n) q) := by
    funext q
    rw [jointTerm, AbcNumberFields.ThetaHeights.thetaExponent_siegelChart, jointDerivative_apply, add_assoc]
  rw [h]
  exact ((jointDerivative _).hasFDerivAt.const_add _).cexp

private lemma mul_le_sq_div_add {c : ℝ} (hc : 0 < c) (b s : ℝ) :
    b * s ≤ b ^ 2 / (Real.pi * c) + Real.pi * c / 4 * s ^ 2 := by
  have hpc : 0 < Real.pi * c := mul_pos Real.pi_pos hc
  have h : b ^ 2 / (Real.pi * c) + Real.pi * c / 4 * s ^ 2 - b * s =
      (Real.pi * c * s - 2 * b) ^ 2 / (4 * (Real.pi * c)) := by
    field_simp
    ring
  have h0 : 0 ≤ (Real.pi * c * s - 2 * b) ^ 2 / (4 * (Real.pi * c)) := by positivity
  linarith

private lemma norm_jointTerm_le {M : ℕ} (ch : Characteristic g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ x : Fin g → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x)
    {R : ℝ} (n : Fin g → ℤ) {p : (SiegelIndex g → ℂ) × (Fin g → ℂ)}
    (ht : 4 * ((Fintype.card (SiegelIndex g) : ℝ) + 1) * ‖p.1‖ ≤ c) (hz : ‖p.2‖ ≤ R) :
    ‖jointTerm M ch τ n p‖ ≤ Real.exp ((2 * Real.pi * R) ^ 2 / (Real.pi * c)) *
      Real.exp (-(Real.pi * c / 4 * (∑ j, |shiftVec M ch.1 n j|) ^ 2)) := by
  set S := ∑ j, |shiftVec M ch.1 n j| with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA : ‖cexp (AbcNumberFields.ThetaHeights.thetaExponent M ch (siegelChart τ p.1) n)‖ ≤
      Real.exp (-(Real.pi * c / 2 * S ^ 2)) := by
    rw [AbcNumberFields.ThetaHeights.norm_exp_thetaExponent, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left
      (AbcNumberFields.ThetaHeights.half_mul_sq_le_im_siegelChart hc ht (shiftVec M ch.1 n)) Real.pi_pos.le
    linarith
  have hB : ‖cexp (zDerivative (shiftVec M ch.1 n) p.2)‖ ≤ Real.exp (2 * Real.pi * R * S) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    refine (Complex.re_le_norm _).trans (((zDerivative _).le_opNorm _).trans ?_)
    have h1 := norm_zDerivative_le (shiftVec M ch.1 n)
    calc ‖zDerivative (shiftVec M ch.1 n)‖ * ‖p.2‖ ≤ 2 * Real.pi * S * R :=
          mul_le_mul h1 hz (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [jointTerm, Complex.exp_add, norm_mul]
  calc _ ≤ Real.exp (-(Real.pi * c / 2 * S ^ 2)) * Real.exp (2 * Real.pi * R * S) :=
        mul_le_mul hA hB (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have h := mul_le_sq_div_add hc0 (2 * Real.pi * R) S
        linarith

private lemma contDiffOn_ball_prod_ball (M : ℕ) (ch : Characteristic g M)
    {τ : Matrix (Fin g) (Fin g) ℂ} {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ x : Fin g → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x) {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℂ 1 (fun p => ∑' n, jointTerm M ch τ n p)
      (Metric.ball (0 : SiegelIndex g → ℂ) (c / (4 * ((Fintype.card (SiegelIndex g) : ℝ) + 1))) ×ˢ
        Metric.ball (0 : Fin g → ℂ) R) := by
  have hN : (0 : ℝ) < 4 * ((Fintype.card (SiegelIndex g) : ℝ) + 1) := by positivity
  set s := Metric.ball (0 : SiegelIndex g → ℂ) (c / (4 * ((Fintype.card (SiegelIndex g) : ℝ) + 1)))
    ×ˢ Metric.ball (0 : Fin g → ℂ) R with hs
  have hsmall : ∀ p ∈ s, 4 * ((Fintype.card (SiegelIndex g) : ℝ) + 1) * ‖p.1‖ ≤ c ∧ ‖p.2‖ ≤ R := by
    rintro p ⟨h1, h2⟩
    rw [mem_ball_zero_iff, lt_div_iff₀ hN] at h1
    rw [mem_ball_zero_iff] at h2
    exact ⟨by linarith, h2.le⟩
  have hsopen : IsOpen s := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hk : 0 < Real.pi * c / 4 := by positivity
  set D := Real.exp ((2 * Real.pi * R) ^ 2 / (Real.pi * c)) with hD
  set K := (Fintype.card (SiegelIndex g) : ℝ) * (2 * Real.pi) + 2 * Real.pi with hK
  have hK0 : 0 ≤ K := by positivity
  have hnorm : ∀ n, ∀ p ∈ s, ‖jointTerm M ch τ n p‖ ≤
      D * Real.exp (-(Real.pi * c / 4 * (∑ j, |shiftVec M ch.1 n j|) ^ 2)) :=
    fun n p hp => norm_jointTerm_le ch hc0 hc n (hsmall p hp).1 (hsmall p hp).2
  have hE : Summable fun n : Fin g → ℤ =>
      Real.exp (-(Real.pi * c / 4 * ∑ j, |shiftVec M ch.1 n j|)) :=
    AbcNumberFields.ThetaHeights.summable_exp_neg_mul_sum_abs hk fun j => ((ch.1 j : ℕ) : ℝ) / M
  have hV : Summable fun n : Fin g → ℤ => D * K * ((Real.exp (Real.pi * c / 4) +
      2 / (Real.pi * c / 4) * Real.exp (Real.pi * c / 4)) *
        Real.exp (-(Real.pi * c / 4 * ∑ j, |shiftVec M ch.1 n j|))) :=
    (hE.mul_left _).mul_left _
  have hbound : ∀ n, ∀ p ∈ s, ‖jointTerm M ch τ n p • jointDerivative (shiftVec M ch.1 n)‖ ≤
      D * K * ((Real.exp (Real.pi * c / 4) +
        2 / (Real.pi * c / 4) * Real.exp (Real.pi * c / 4)) *
          Real.exp (-(Real.pi * c / 4 * ∑ j, |shiftVec M ch.1 n j|))) := by
    intro n p hp
    rw [norm_smul]
    set S := ∑ j, |shiftVec M ch.1 n j| with hSdef
    have h1 := hnorm n p hp
    have h2 := norm_jointDerivative_le (shiftVec M ch.1 n)
    have h3 := AbcNumberFields.ThetaHeights.sq_mul_exp_neg_mul_sq_le hk S
    have h4 := AbcNumberFields.ThetaHeights.exp_neg_mul_sq_le hk.le S
    have hD0 : 0 ≤ D * K := mul_nonneg (Real.exp_pos _).le hK0
    calc _ ≤ D * Real.exp (-(Real.pi * c / 4 * S ^ 2)) * (K * (1 + S ^ 2)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = D * K * (Real.exp (-(Real.pi * c / 4 * S ^ 2)) +
          S ^ 2 * Real.exp (-(Real.pi * c / 4 * S ^ 2))) := by ring
      _ ≤ D * K * (Real.exp (Real.pi * c / 4) * Real.exp (-(Real.pi * c / 4 * S)) +
          2 / (Real.pi * c / 4) * Real.exp (Real.pi * c / 4) *
            Real.exp (-(Real.pi * c / 4 * S))) :=
          mul_le_mul_of_nonneg_left (add_le_add h4 h3) hD0
      _ = _ := by ring
  have h0 : ((0 : SiegelIndex g → ℂ), (0 : Fin g → ℂ)) ∈ s :=
    ⟨Metric.mem_ball_self (div_pos hc0 hN), Metric.mem_ball_self hR⟩
  have hsum0 : Summable fun n => jointTerm M ch τ n (0, 0) := by
    refine ((hE.mul_left (Real.exp (Real.pi * c / 4))).mul_left D).of_norm_bounded fun n => ?_
    refine (hnorm n _ h0).trans ?_
    exact mul_le_mul_of_nonneg_left (AbcNumberFields.ThetaHeights.exp_neg_mul_sq_le hk.le _) (Real.exp_pos _).le
  have hHas : ∀ p ∈ s, HasFDerivAt (fun p => ∑' n, jointTerm M ch τ n p)
      (∑' n, jointTerm M ch τ n p • jointDerivative (shiftVec M ch.1 n)) p := fun p hp =>
    hasFDerivAt_tsum_of_isPreconnected hV hsopen
      ((convex_ball _ _).prod (convex_ball _ _)).isPreconnected
      (fun n q _ => hasFDerivAt_jointTerm M ch τ n q) hbound h0 hsum0 hp
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hsopen]
  refine ⟨fun p hp => (hHas p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine (continuousOn_tsum (fun n => ?_) hV hbound).congr fun p hp => (hHas p hp).fderiv
  exact (continuous_iff_continuousAt.2 fun p =>
    ((hasFDerivAt_jointTerm M ch τ n p).continuousAt.smul continuousAt_const)).continuousOn

theorem thetaFunctionSmooth_holds : ThetaFunctionSmooth := by
  intro g M τ hτ
  obtain ⟨c, hc0, hc⟩ := AbcNumberFields.ThetaHeights.exists_mul_sq_sum_abs_le hτ.2
  have hN : (0 : ℝ) < 4 * ((Fintype.card (SiegelIndex g) : ℝ) + 1) := by positivity
  have hε : 0 < c / (4 * ((Fintype.card (SiegelIndex g) : ℝ) + 1)) := div_pos hc0 hN
  refine ⟨_, hε, fun t ht => AbcNumberFields.ThetaHeights.siegel_siegelChart hτ.1 hc0 hc ?_, fun ch => ?_⟩
  · rw [lt_div_iff₀ hN] at ht
    linarith
  have hF : (fun p : (SiegelIndex g → ℂ) × (Fin g → ℂ) =>
      thetaFunction M (siegelChart τ p.1) p.2 ch) = fun p => ∑' n, jointTerm M ch τ n p :=
    funext fun p => thetaFunction_eq_tsum M ch τ p
  rw [hF]
  refine contDiffOn_of_locally_contDiffOn fun p _ => ⟨Set.univ ×ˢ Metric.ball 0 (‖p.2‖ + 1),
    isOpen_univ.prod Metric.isOpen_ball, ⟨trivial, mem_ball_zero_iff.2 (by linarith)⟩,
    (contDiffOn_ball_prod_ball M ch hc0 hc (R := ‖p.2‖ + 1) (by positivity)).mono ?_⟩
  rintro q ⟨⟨h1, -⟩, -, h2⟩
  exact ⟨h1, h2⟩

end AbcNumberFields.ThetaHeights
