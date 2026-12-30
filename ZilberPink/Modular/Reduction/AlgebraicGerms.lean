import Mathlib
import ZilberPink.Modular.Reduction.Statement
import ZilberPink.Modular.Reduction.FieldEmbeddings
import ZilberPink.ModularCurves.JInvariant.Surjectivity
import ZilberPink.ModularCurves.JInvariant.Lemmas
import ZilberPink.ModularCurves.GeneralField.LargeOrbitsConditional
import ZilberPink.ModularCurves.GeneralField.Specialisation
import ZilberPink.ModularCurves.GeneralField.Algebraicity
import ZilberPink.ModularCurves.GaloisOrbits.LargeOrbitsConditional
import ZilberPink.ModularCurves.GaloisOrbits.HeightBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z.K2Algebraic

theorem t4_core (a b c d x y u v : ℝ) (hre : a * x + b = c * (u * x - v * y) + d * u)
    (him : a * y = c * (u * y + v * x) + d * v) :
    v * ((c * x + d) ^ 2 + (c * y) ^ 2) = (a * d - b * c) * y := by
  linear_combination (-(c * x + d)) * him + (c * y) * hre

theorem int_one_le_abs {c : ℝ} (h : ∃ m : ℤ, c = m) (hc : c ≠ 0) : 1 ≤ |c| := by
  obtain ⟨m, rfl⟩ := h
  have hm : m ≠ 0 := by exact_mod_cast hc
  have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa [Int.cast_abs] using h2

theorem t4_bound (a b c d x y u v : ℝ) (ha : ∃ m : ℤ, a = m) (hb : ∃ m : ℤ, b = m)
    (hc : ∃ m : ℤ, c = m) (hd : ∃ m : ℤ, d = m) (hN : 0 < a * d - b * c)
    (hx : |x| ≤ 1 / 2) (hu : |u| ≤ 1 / 2) (hy : 4 / 5 ≤ y) (hv : 4 / 5 ≤ v)
    (hre : a * x + b = c * (u * x - v * y) + d * u)
    (him : a * y = c * (u * y + v * x) + d * v) :
    |a| ≤ 10 * (a * d - b * c) ^ 2 ∧ |b| ≤ 10 * (a * d - b * c) ^ 2 ∧
      |c| ≤ 10 * (a * d - b * c) ^ 2 ∧ |d| ≤ 10 * (a * d - b * c) ^ 2 := by
  have hN1 : 1 ≤ a * d - b * c := by
    obtain ⟨ma, rfl⟩ := ha
    obtain ⟨mb, rfl⟩ := hb
    obtain ⟨mc, rfl⟩ := hc
    obtain ⟨md, rfl⟩ := hd
    have e : (ma : ℝ) * md - mb * mc = ((ma * md - mb * mc : ℤ) : ℝ) := by push_cast; ring
    rw [e] at hN ⊢
    have h0 : (0 : ℤ) < ma * md - mb * mc := by exact_mod_cast hN
    have h1 : (1 : ℤ) ≤ ma * md - mb * mc := h0
    exact_mod_cast h1
  have hy0 : 0 < y := by linarith
  have hv0 : 0 < v := by linarith
  have K1 := t4_core a b c d x y u v hre him
  have K2 := t4_core d (-b) (-c) a u v x y (by linear_combination -hre) (by linear_combination -him)
  generalize hNdef : a * d - b * c = N at *
  have hNN : N ≤ N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hN1 hN.le
    rw [mul_one] at h; rw [sq]; exact h
  have K2' : y * ((a - c * u) ^ 2 + (c * v) ^ 2) = N * v := by
    have e : d * a - -b * -c = N := by rw [← hNdef]; ring
    rw [← e, ← K2]; ring
  by_cases hc0 : c = 0
  · subst hc0
    have hN' : N = a * d := by rw [← hNdef]; ring
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hN'; linarith
    have hd0 : d ≠ 0 := by intro h; rw [h, mul_zero] at hN'; linarith
    have ha1 := int_one_le_abs ha ha0
    have hd1 := int_one_le_abs hd hd0
    have hadN : |a| * |d| = N := by rw [← abs_mul, ← hN']; exact abs_of_pos hN
    have haN : |a| ≤ N := by
      have := le_mul_of_one_le_right (abs_nonneg a) hd1; linarith only [this, hadN]
    have hdN : |d| ≤ N := by
      have := le_mul_of_one_le_left (abs_nonneg d) ha1; linarith only [this, hadN]
    have hb' : b = d * u - a * x := by linarith
    have hbN : |b| ≤ N := by
      rw [hb']
      calc |d * u - a * x| ≤ |d * u| + |a * x| := abs_sub _ _
        _ = |d| * |u| + |a| * |x| := by rw [abs_mul, abs_mul]
        _ ≤ |d| * (1 / 2) + |a| * (1 / 2) := by gcongr
        _ ≤ N := by linarith only [haN, hdN]
    refine ⟨by linarith only [haN, hNN, hN1], by linarith only [hbN, hNN, hN1], ?_,
      by linarith only [hdN, hNN, hN1]⟩
    simp only [abs_zero]; positivity
  · have hc1 := int_one_le_abs hc hc0
    have hc2 : 1 ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact one_le_mul_of_one_le_of_one_le hc1 hc1
    have hcc : |c| ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact le_mul_of_one_le_left (abs_nonneg c) hc1
    have A1 : v * c ^ 2 * y * y ≤ N * y := by
      have e : v * c ^ 2 * y * y = N * y - v * (c * x + d) ^ 2 := by rw [← K1]; ring
      have := mul_nonneg hv0.le (sq_nonneg (c * x + d))
      linarith only [e, this]
    have A2 : v * c ^ 2 * y ≤ N := le_of_mul_le_mul_right A1 hy0
    have hyv : y * v ≤ N := by
      have h := mul_le_mul_of_nonneg_left hc2 (mul_pos hy0 hv0).le
      have e : y * v * c ^ 2 = v * c ^ 2 * y := by ring
      linarith only [h, e, A2]
    have hyv' : 16 / 25 ≤ y * v := by
      have h := mul_le_mul hy hv (by norm_num) hy0.le
      linarith only [h]
    have hc2N : c ^ 2 ≤ 2 * N := by
      have h1 := mul_le_mul_of_nonneg_left hyv' (sq_nonneg c)
      have e : c ^ 2 * (y * v) = v * c ^ 2 * y := by ring
      linarith
    have hNn : 0 ≤ N := by linarith
    have hyN : y ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left hv hy0.le
      linarith
    have hvN : v ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left hy hv0.le
      linarith
    have e4 : (2 * N) ^ 2 = 4 * N ^ 2 := by ring
    have P1 : (c * x + d) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : v * (c * x + d) ^ 2 ≤ N * y := by
        have e : v * (c * x + d) ^ 2 = N * y - v * (c * y) ^ 2 := by rw [← K1]; ring
        have := mul_nonneg hv0.le (sq_nonneg (c * y))
        linarith
      have h1 := mul_le_mul_of_nonneg_right hv (sq_nonneg (c * x + d))
      have h2 := mul_le_mul_of_nonneg_left hyN hNn
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [e4]; have := sq_nonneg N; linarith
    have P2 : (a - c * u) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : y * (a - c * u) ^ 2 ≤ N * v := by
        have e : y * (a - c * u) ^ 2 = N * v - y * (c * v) ^ 2 := by rw [← K2']; ring
        have := mul_nonneg hy0.le (sq_nonneg (c * v))
        linarith
      have h1 := mul_le_mul_of_nonneg_right hy (sq_nonneg (a - c * u))
      have h2 := mul_le_mul_of_nonneg_left hvN hNn
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [e4]; have := sq_nonneg N; linarith
    have hN0 : 0 ≤ 2 * N := by linarith
    have Q1 : |c * x + d| ≤ 2 * N := by
      have := sq_le_sq.mp P1; rwa [abs_of_nonneg hN0] at this
    have Q2 : |a - c * u| ≤ 2 * N := by
      have := sq_le_sq.mp P2; rwa [abs_of_nonneg hN0] at this
    have hdN : |d| ≤ 3 * N := by
      have e : d = (c * x + d) - c * x := by ring
      calc |d| = |(c * x + d) - c * x| := by rw [← e]
        _ ≤ |c * x + d| + |c * x| := abs_sub _ _
        _ = |c * x + d| + |c| * |x| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, hc2N]
    have haN : |a| ≤ 3 * N := by
      have e : a = (a - c * u) + c * u := by ring
      calc |a| = |(a - c * u) + c * u| := by rw [← e]
        _ ≤ |a - c * u| + |c * u| := abs_add_le _ _
        _ = |a - c * u| + |c| * |u| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, hc2N]
    have hbN : |b| ≤ 10 * N ^ 2 := by
      have e : b * c = a * d - N := by rw [← hNdef]; ring
      have h1 : |b| ≤ |b| * |c| := le_mul_of_one_le_right (abs_nonneg b) hc1
      have h2 : |b| * |c| = |a * d - N| := by rw [← abs_mul, e]
      have h3 : |a * d - N| ≤ |a| * |d| + N := by
        calc |a * d - N| ≤ |a * d| + |N| := abs_sub _ _
          _ = |a| * |d| + N := by rw [abs_mul, abs_of_pos hN]
      have h4 : |a| * |d| ≤ 3 * N * (3 * N) := by
        apply mul_le_mul haN hdN (abs_nonneg _); linarith only [hN1]
      have e9 : 3 * N * (3 * N) = 9 * N ^ 2 := by ring
      linarith only [h1, h2, h3, h4, e9, hNN]
    refine ⟨by linarith only [haN, hNN, hN1], hbN, by linarith only [hcc, hc2N, hNN, hN1],
      by linarith only [hdN, hNN, hN1]⟩

theorem t4_10 (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ) (hint : ∀ r s : Fin 2, ∃ m : ℤ, g r s = m)
    (hdet : 0 < g.det) (hzr : |z.re| ≤ 1 / 2) (hzi : Real.sqrt 3 / 2 ≤ z.im) (hwr : |w.re| ≤ 1 / 2)
    (hwi : Real.sqrt 3 / 2 ≤ w.im)
    (heq : ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)))
    (r s : Fin 2) : |g r s| ≤ 10 * g.det ^ 2 := by
  have h85 : (8 / 5 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (8 / 5 : ℝ) = Real.sqrt ((8 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hy : 4 / 5 ≤ z.im := by linarith
  have hv : 4 / 5 ≤ w.im := by linarith
  have hre : g 0 0 * z.re + g 0 1 = g 1 0 * (w.re * z.re - w.im * z.im) + g 1 1 * w.re := by
    have := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have him : g 0 0 * z.im = g 1 0 * (w.re * z.im + w.im * z.re) + g 1 1 * w.im := by
    have := congrArg Complex.im heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have hdet' : g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two g
  rw [hdet'] at hdet ⊢
  obtain ⟨h1, h2, h3, h4⟩ := t4_bound (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.re z.im w.re w.im
    (hint 0 0) (hint 0 1) (hint 1 0) (hint 1 1) hdet hzr hwr hy hv hre him
  fin_cases r <;> fin_cases s
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end ZilberPinkModular.Z.K2Algebraic

namespace ZilberPinkModular.Z.K2Algebraic

open Filter

theorem modRel_one (y : ℂ) : ZilberPinkModularCurves.ModRel 1 y y := by
  obtain ⟨τ, rfl⟩ := ZilberPinkModularCurves.J.J2_holds y
  exact ⟨τ, τ, by simp, rfl, rfl⟩

theorem jC_coe_eq_modularCurves_jF (τ : UpperHalfPlane) : ZilberPinkModular.modularJComplex (τ : ℂ) = ZilberPinkModularCurves.modularJ τ := by
  have h : 0 < (τ : ℂ).im := τ.im_pos
  unfold ZilberPinkModular.modularJComplex
  rw [dif_pos h]

theorem modularJComplex_eq_curves_of_im_pos {z : ℂ} (hz : 0 < z.im) : ZilberPinkModular.modularJComplex z = ZilberPinkModularCurves.modularJComplex₂ z := by
  have e : z = ((UpperHalfPlane.mk z hz : UpperHalfPlane) : ℂ) := rfl
  rw [e, jC_coe_eq_modularCurves_jF, ZilberPinkModularCurves.jC_coe_eq_jF]

theorem exists_fd_lift (y : ℂ) :
    ∃ z : ℂ, 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖ ∧ ZilberPinkModular.modularJComplex z = y := by
  obtain ⟨τ, rfl⟩ := ZilberPinkModularCurves.J.J2_holds y
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  refine ⟨((γ • τ : UpperHalfPlane) : ℂ), (γ • τ).im_pos, hγ.2, ?_, ?_⟩
  · have h1 : 1 ≤ Complex.normSq ((γ • τ : UpperHalfPlane) : ℂ) := hγ.1
    have h2 := Complex.sq_norm ((γ • τ : UpperHalfPlane) : ℂ)
    by_contra hlt
    rw [not_le] at hlt
    have h3 := norm_nonneg ((γ • τ : UpperHalfPlane) : ℂ)
    nlinarith
  · rw [jC_coe_eq_modularCurves_jF]
    exact (ZilberPinkModularCurves.J.J1_holds.2.1 γ τ).1

theorem fd_im {z : ℂ} (hz : 0 < z.im) (hr : |z.re| ≤ 1 / 2) (hn : 1 ≤ ‖z‖) :
    Real.sqrt 3 / 2 ≤ z.im := by
  have h1 : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have h2 : z.re ^ 2 ≤ 1 / 4 := by
    have h := sq_abs z.re
    nlinarith [abs_nonneg z.re]
  have h3 : (3 : ℝ) ≤ (2 * z.im) ^ 2 := by nlinarith
  have h4 : Real.sqrt 3 ≤ 2 * z.im := by
    calc Real.sqrt 3 ≤ Real.sqrt ((2 * z.im) ^ 2) := Real.sqrt_le_sqrt h3
      _ = 2 * z.im := Real.sqrt_sq (by linarith)
  linarith

theorem lower_left_ne_zero_of_fixed_of_two_le_det (g : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) (hz : 0 < z.im) (hp : ZilberPinkModularCurves.J.Prim g)
    (hm : ZilberPinkModularCurves.MobiusRel g z z) (h2 : 2 ≤ g.det) : g 1 0 ≠ 0 := by
  intro h0
  obtain ⟨-, heq⟩ := hm
  rw [h0] at heq
  have him := congrArg Complex.im heq
  have hre := congrArg Complex.re heq
  simp only [Int.cast_zero, zero_mul, zero_add, Complex.add_im, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.add_re, Complex.mul_re] at him hre
  have had : ((g 0 0 : ℤ) : ℝ) = ((g 1 1 : ℤ) : ℝ) := by
    have h : (((g 0 0 : ℤ) : ℝ) - ((g 1 1 : ℤ) : ℝ)) * z.im = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h hz.ne'
  have had' : g 0 0 = g 1 1 := by exact_mod_cast had
  have hb : g 0 1 = 0 := by
    have h : ((g 0 1 : ℤ) : ℝ) = 0 := by rw [had] at hre; linarith
    exact_mod_cast h
  have hdet : g.det = g 0 0 * g 0 0 := by rw [Matrix.det_fin_two, h0, hb, ← had']; ring
  have hu := hp (g 0 0) (fun i j => by
    fin_cases i <;> fin_cases j <;> simp [h0, hb, had'])
  rcases Int.isUnit_iff.1 hu with h | h <;> rw [hdet, h] at h2 <;> norm_num at h2

end ZilberPinkModular.Z.K2Algebraic

namespace ZilberPinkModular.Z.K2Algebraic

noncomputable section

theorem shape_exists {n : ℕ} (y : Fin n → ℂ) (r : ℕ) (h : PointSpecialDimLe y r) :
    ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ Shape p.1 p.2.1 p.2.2 y := by
  classical
  unfold PointSpecialDimLe ZilberPinkModular.LiesInSpecialDimLe at h
  obtain ⟨T, hT, hi⟩ := h
  let Cm : Finset (Fin n) := Finset.univ.filter (fun i => ZilberPinkModularCurves.IsCMValue (y i))
  have hCm : ∀ i, i ∈ Cm ↔ ZilberPinkModularCurves.IsCMValue (y i) := fun i => by simp [Cm]
  have hex : ∀ i, ∃ j, ((i ∈ Cm ∨ i ∈ T) → j = i) ∧
      (i ∉ Cm → j ∈ T ∧ j ∉ Cm ∧ ∃ N : ℕ, ZilberPinkModularCurves.ModRel N (y j) (y i)) := by
    intro i
    by_cases hc : i ∈ Cm
    · exact ⟨i, fun _ => rfl, fun h => absurd hc h⟩
    by_cases hiT : i ∈ T
    · exact ⟨i, fun _ => rfl, fun _ => ⟨hiT, hc, 1, modRel_one _⟩⟩
    rcases hi i with ⟨c, hcm, hcv⟩ | ⟨j, hj, N, hN⟩
    · exact absurd ((hCm i).2 (by rw [hcv y (Set.mem_singleton y)]; exact hcm)) hc
    · refine ⟨j, fun h => ?_, fun _ => ⟨hj, fun hjc => hc ((hCm i).2 ?_), N,
        hN y (Set.mem_singleton y)⟩⟩
      · rcases h with h | h
        · exact absurd h hc
        · exact absurd h hiT
      · exact (ZilberPinkModularCurves.J.modularRelPreservesCM_holds N _ _ (hN y (Set.mem_singleton y))).1 ((hCm j).1 hjc)
  choose a ha using hex
  exact ⟨⟨T, Cm, a⟩, hT, hCm, fun i hi => (ha i).1 (Or.inl hi), fun i hi => (ha i).1 (Or.inr hi),
    fun i hi => (ha i).2 hi⟩

theorem mem_zeroSet_mapPolysToComplex {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (Gs : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ)
    (h : ∀ F ∈ Gs, MvPolynomial.aeval y F = 0) : y ∈ ZilberPinkModular.ZeroSet (mapPolysToComplex Gs) := by
  intro F hF
  unfold mapPolysToComplex at hF
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hF
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  exact h G hG

theorem aeval_conj {n : ℕ} {K0 : IntermediateField ℚ ℂ} (σ : ℂ →ₐ[K0] ℂ) (y : Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    MvPolynomial.aeval (fun i => σ (y i)) F = σ (MvPolynomial.aeval y F) :=
  (MvPolynomial.comp_aeval_apply y σ F).symm

end

end ZilberPinkModular.Z.K2Algebraic
