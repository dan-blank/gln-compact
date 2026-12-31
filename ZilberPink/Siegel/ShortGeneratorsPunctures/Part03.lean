import ZilberPink.Siegel.ShortGeneratorsPunctures.CoveringSections
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)

theorem infDist_pos' {P : Set ℂ} (hP : P.Finite) (hn : P.Nonempty) {s : ℂ} (hs : s ∉ P) : 0 < infDist s P :=
  (hP.isClosed.notMem_iff_infDist_pos hn).1 hs

theorem isShortStepOff_of_norm_sub_le_infDist {P : Set ℂ} (hP : P.Finite) (hn : P.Nonempty) {s t : ℂ} (hs : s ∉ P)
    (h : ‖s - t‖ ≤ infDist s P / 11) : IsShortStepOff P s t := by
  have h0 := infDist_pos' hP hn hs
  have h1 := infDist_le_infDist_add_dist (x := s) (y := t) (s := P)
  rw [dist_eq_norm] at h1
  refine ⟨hs, fun ht => ?_, ?_⟩
  · rw [infDist_zero_of_mem ht] at h1; linarith
  · rw [le_div_iff₀ (by norm_num), le_min_iff]
    constructor <;> linarith

theorem IsShortStepOff.symm {P : Set ℂ} (s t : ℂ) (h : IsShortStepOff P s t) : IsShortStepOff P t s :=
  ⟨h.2.1, h.1, by rw [norm_sub_rev, min_comm]; exact h.2.2⟩

theorem arsinh_step (v w : ℝ) (h : v + √(1 + v ^ 2) / 11 ≤ w) : Real.arsinh v + 1 / 12 ≤ Real.arsinh w := by
  rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_add, Real.sinh_arsinh, Real.cosh_arsinh]
  have h1 : v ≤ √(1 + v ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 := Real.one_le_cosh (1 / 12 : ℝ)
  have h3 := Real.cosh_add_sinh (1 / 12 : ℝ)
  have h4 : Real.exp (1 / 12) ≤ 12 / 11 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 12) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  have h5 := Real.sqrt_nonneg (1 + v ^ 2)
  nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 h2), mul_le_mul_of_nonneg_left h4 h5]

theorem arsinh_le (v w : ℝ) (hw : 0 ≤ w) (h : v ≤ 2 * w) : Real.arsinh v ≤ 2 * Real.log (2 + w) := by
  refine (Real.arsinh_le_arsinh.2 h).trans ?_
  have h1 : √(1 + (2 * w) ^ 2) ≤ 1 + 2 * w := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  rw [Real.arsinh, show 2 * Real.log (2 + w) = Real.log ((2 + w) ^ 2) by rw [Real.log_pow]; norm_num]
  exact Real.log_le_log (by positivity) (by nlinarith)

theorem segmentChainBound_holds : SegmentChainBound := by
  intro P a u η L x k hP hn hu hη hp hx0 hxL hk
  let c : ℂ → ℂ := fun p => (p - a) * (starRingEnd ℂ) u
  have hc : ∀ (s : ℝ) p, ‖a + s * u - p‖ = ‖c p - s‖ := fun s p => by
    have h1 : u * (starRingEnd ℂ) u = 1 := by rw [mul_conj, normSq_eq_norm_sq, hu]; simp
    rw [show c p - s = (p - (a + s * u)) * (starRingEnd ℂ) u by simp only [c]; linear_combination (s : ℂ) * h1,
      norm_mul, Complex.norm_conj, hu, mul_one, norm_sub_rev]
  have hlow : ∀ s : ℝ, ∀ p ∈ P, η * √(1 + ((s - (c p).re) / η) ^ 2) ≤ ‖a + s * u - p‖ := fun s p hpP => by
    rw [hc, ← le_div_iff₀' hη]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : η ^ 2 ≤ (c p).im ^ 2 := by rw [← sq_abs (c p).im]; gcongr; exact (hp p hpP).1
    rw [div_pow, div_pow, Complex.sq_norm, normSq_apply, le_div_iff₀ (by positivity), add_mul,
      div_mul_cancel₀ _ (by positivity)]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im]
    nlinarith
  have hnot : ∀ s : ℝ, a + s * u ∉ P := fun s hs => by
    have := hlow s _ hs
    rw [sub_self, norm_zero] at this
    exact absurd this (not_le.2 (by positivity))
  let Φ : ℝ → ℝ := fun s => ∑ p ∈ hP.toFinset, Real.arsinh ((s - (c p).re) / η)
  have key : ∀ j : ℕ, ∃ s : ℝ, 0 ≤ s ∧ s ≤ x ∧ Steps (IsShortStepOff P) j a (a + s * u) ∧ (s = x ∨ Φ 0 + j / 12 ≤ Φ s) := by
    intro j
    induction j with
    | zero => exact ⟨0, le_rfl, hx0, steps_zero.2 (by simp), Or.inr (by simp)⟩
    | succ j ih =>
      obtain ⟨s, s0, sx, hs, hΦ⟩ := ih
      have R0 := infDist_pos' hP hn (hnot s)
      obtain ⟨p, hpP, hR⟩ := hP.isCompact.exists_infDist_eq_dist hn (a + s * u)
      have hop : ∀ s' : ℝ, s ≤ s' → s' ≤ s + infDist (a + s * u) P / 11 →
          Steps (IsShortStepOff P) (j + 1) a (a + s' * u) := fun s' a1 a2 => by
        refine steps_succ.2 ⟨_, hs, isShortStepOff_of_norm_sub_le_infDist hP hn (hnot s) ?_⟩
        rw [norm_sub_rev, show a + s' * u - (a + s * u) = ((s' - s : ℝ) : ℂ) * u by push_cast; ring, norm_mul, hu,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      by_cases hx : x ≤ s + infDist (a + s * u) P / 11
      · exact ⟨x, hx0, le_rfl, hop x sx hx, Or.inl rfl⟩
      refine ⟨_, by linarith, (not_le.1 hx).le, hop _ (by linarith) le_rfl, Or.inr ?_⟩
      have h1 := hΦ.resolve_left fun e => hx (by linarith)
      have h2 := hlow s p hpP
      rw [← dist_eq_norm, ← hR] at h2
      generalize infDist (a + s * u) P = R at R0 h2
      have h3 : Φ s + 1 / 12 ≤ Φ (s + R / 11) := by
        simp only [Φ]
        rw [← Finset.add_sum_erase _ _ (hP.mem_toFinset.2 hpP), ← Finset.add_sum_erase _ _ (hP.mem_toFinset.2 hpP),
          add_right_comm]
        refine add_le_add (arsinh_step _ _ ?_) (Finset.sum_le_sum fun p' _ => Real.arsinh_le_arsinh.2 ?_)
        · rw [← le_div_iff₀' hη] at h2
          have : (s + R / 11 - (c p).re) / η = (s - (c p).re) / η + R / η / 11 := by ring
          linarith
        · gcongr; linarith
      push_cast
      linarith
  obtain ⟨s, s0, sx, hs, hΦ⟩ := key k
  rcases hΦ with rfl | hΦ
  · exact hs
  exfalso
  have w0 : 0 ≤ L / η := div_nonneg (hx0.trans hxL) hη.le
  have l0 : 0 < Real.log (2 + L / η) := Real.log_pos (by linarith)
  have hre : ∀ p ∈ hP.toFinset, |(c p).re| ≤ L := fun p hpP => by
    refine (abs_re_le_norm _).trans ?_
    simp only [c]
    rw [norm_mul, Complex.norm_conj, hu, mul_one]
    exact (hp p (hP.mem_toFinset.1 hpP)).2
  have h1 : Φ s - Φ 0 ≤ hP.toFinset.card • (4 * Real.log (2 + L / η)) := by
    simp only [Φ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_card_nsmul _ _ _ fun p hpP => ?_
    have a0 := abs_le.1 (hre p hpP)
    have a1 := arsinh_le ((s - (c p).re) / η) _ w0 (by rw [← mul_div_assoc]; gcongr; linarith)
    have a2 := arsinh_le (-((0 - (c p).re) / η)) _ w0 (by rw [← mul_div_assoc, ← neg_div]; gcongr; linarith)
    rw [Real.arsinh_neg] at a2
    linarith
  rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card P hP] at h1
  have n0 : (0 : ℝ) < P.ncard := by exact_mod_cast (Set.ncard_pos hP).2 hn
  nlinarith [mul_pos n0 l0]

theorem avoid {P : Set ℂ} (hP : P.Finite) (f : ℂ → ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ j : ℕ, j ≤ P.ncard ∧ ∀ p ∈ P, η ≤ |f p - 2 * j * η| := by
  by_contra hc
  push Not at hc
  choose! φ h1 h2 using hc
  obtain ⟨i, hi, j, hj, hne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (P.ncard + 1))
    (t := hP.toFinset) (f := φ) (by rw [Finset.card_range, Set.ncard_eq_toFinset_card P hP]; omega)
    fun j hj => hP.mem_toFinset.2 (h1 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
  have a1 := abs_lt.1 (h2 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have a2 := abs_lt.1 (h2 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
  rw [e] at a1
  rcases lt_or_gt_of_ne hne with h | h
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith [a1.1, a1.2, a2.1, a2.2]
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    nlinarith [a1.1, a1.2, a2.1, a2.2]

end SiegelZilberPink.SiegelHeightBound
