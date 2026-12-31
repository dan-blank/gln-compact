import GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.PatchTermNearCycles
import GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.ClosedFormDecomposition

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Filter Topology Matrix Metric
open Polar (pol move invar congruence)
open Newton (dom)
open FormsAsCovers.Infinity.Norm (Setup Atlas Line Same Bounds cx Fn)
open scoped ContDiff

variable {P : Type} {Y : Tests.Space P} {n m N : ℕ} {F : Setup Y} {A : Atlas n F.toFibre} {δ y₀ : ℝ} {x : Point n}

theorem unit_mem {p α : Fin n → ℂ} (one : ‖p‖ = 1) : (unit, p, α) ∈ dom n := ⟨fun (z : p = 0) => by simp [z] at one, by simp [detAt, unit]⟩

theorem exists_eta (n d) : ∃ T ≥ 0, ∀ x ∈ dom n, ‖x.2.1‖ = 1 → ‖Thom.etaPow n d x‖ ≤ T := by
  obtain ⟨T, l⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_bound_of_continuousOn (f := fun p => Thom.etaPow n d (unit, p, 0)) fun p m =>
    (ContinuousAt.comp (f := fun p => ((unit, p, 0) : Point n)) ((Thom.etaPow n d).smooth _ (unit_mem (by simpa using m))).continuousAt (by fun_prop)).continuousWithinAt
  refine ⟨max 0 T, le_max_left .., fun x hx one => le_max_of_le_right (le_of_eq_of_le (congrArg _ ?_) (l x.2.1 (by simpa)))⟩
  clear l
  induction d with
  | zero => exact (Thom.oneForm_apply hx).trans (Thom.oneForm_apply (unit_mem one)).symm
  | succ d h => simp only [Thom.etaPow_succ, Thom.fubiniStudyForm_apply hx, Thom.fubiniStudyForm_apply (unit_mem one), h, Thom.wedgeDelLogNormSq, show ∀ i, Newton.dualP i x = Newton.dualP i (unit, x.2.1, 0) from fun _ => by simp [Newton.dualP]]

variable [NeZero n]

theorem exists_small (crude : A.WeakAtlasBound y₀) (d) : ∃ E : ℕ, ∀ {R K Φ x} {t : ℂ}, x ∈ A.Ω → Bounds R x → ‖x.2.1‖ = 1 → IsUnitScalingInvariant Φ → Mild Φ x K → ‖t‖ ≤ 1 →
    A.Small x d (volume d t Φ) (K * R ^ E) := by
  obtain ⟨C, frame⟩ := crude.frame
  obtain ⟨T, T0, eta⟩ := exists_eta n d
  obtain ⟨E, last⟩ := pol fun R => 4 * (R * R) ^ 2 * R ^ 4 * (1 + Fintype.card (Idx n) * R ^ C) ^ 2 *
    (Fintype.card (Finset (Idx n)) * (T * R ^ Fintype.card (Idx n) * (R ^ C) ^ (2 * d)))
  refine ⟨E, fun {R K Φ x t} mem b one ph mild small => ?_⟩
  obtain ⟨p, α, det⟩ := A.ne mem
  obtain ⟨i, frame⟩ := frame R x mem b
  obtain ⟨k, e⟩ := exists_chartLog frame.ne α
  obtain ⟨f, g⟩ := exists_germ p α (mild.1.mono fun y s => ⟨s, fun c d e => ph c d e y⟩)
  have R1 : 1 ≤ R := by linarith [b.two]
  have K0 := mild.nonneg
  have shut := Norm.closed_hessProd fun _ : Fin d => k
  have closed (s) : Norm.Dif s (fun y => t • Norm.hessProd (fun _ : Fin d => k) y) = fun _ => 0 := by
    rw [shut.Dif_smul contDiff_const]; simp [← Pi.zero_def]
  have val := frame.form (w := t • Thom.etaPow n d x) (k := 2 * d) (c := T * R ^ Fintype.card (Idx n))
    (fun _ => by rw [map_smul, etaPow_eq ⟨p, det⟩ frame.ne e, Norm.radial_hessProd, smul_zero]) (fun s ne => by simp [(Thom.etaPow_leaf d).2 x s ne]) fun s =>
      mul_le_mul (by grw [norm_le_pi_norm, norm_smul, small, one_mul, eta x ⟨p, det⟩ one]) (by
        trans ∏ _ ∈ s, R
        · gcongr with a
          · exact fun _ _ => Norm.unitOf_nonneg _
          obtain (_ | _) | _ | _ := a <;> simp [Norm.unitOf, R1, (Polar.norm_point x).2.2.trans b.norm]
        rw [Finset.prod_const]; exact pow_le_pow_right₀ R1 s.card_le_univ) (Finset.prod_nonneg fun _ _ => Norm.unitOf_nonneg _) T0
  rw [etaPow_eq ⟨p, det⟩ frame.ne e] at val
  have u := (Atlas.small_iff (A := A) (u := fun y => t • Norm.hessProd (fun _ : Fin d => k) y)).2 ⟨val, fun s => by rw [closed]; exact .of_le .zero val.nonneg, by
    rw [closed, (Norm.closed_const₂ 0).closed]; exact .of_le .zero val.nonneg⟩
  let S : Point n →L[ℝ] Point n := (ContinuousLinearMap.id ..).prodMap (((1 : ℂ) • ContinuousLinearMap.id ℝ (Fin n → ℂ)).prodMap ((‖x.2.2‖ : ℂ) • .id ..))
  have lin : Mild (rescale 1 ‖x.2.2‖) (rescale 1 (‖x.2.2‖ : ℂ)⁻¹ x) (R * R) := Mild.linear S R1 (by linarith) (fun y => by
      have := le_mul_of_one_le_left (norm_nonneg y) R1
      obtain ⟨a, c, d⟩ := Polar.norm_point y
      exact norm_prod_le_iff.2 ⟨a.trans this, norm_prod_le_iff.2 ⟨by simpa [S] using c.trans this, (norm_smul_le (‖x.2.2‖ : ℂ) y.2.2).trans
        (mul_le_mul (by simpa using (Polar.norm_point x).2.2.trans b.norm) d (norm_nonneg _) (by linarith))⟩⟩)
    (norm_prod_le_iff.2 ⟨(norm_fst_le x).trans b.norm, by simp [rescale, norm_smul, α, one, R1]⟩)
  obtain ⟨l₀, l₁, l₂⟩ := Norm.Two.der_le (h := f) (lin.comp (g := f.1) (a := K) (by
    convert mild.congr g; simp [rescale, smul_smul, -Complex.coe_smul, α]) (by nlinarith)).2 b
  have up (j) (l : j ≤ 4) : 2 * K * (R * R) ^ 2 * R ^ j ≤ 2 * (2 * K * (R * R) ^ 2) * R ^ 4 :=
    mul_le_mul (le_mul_of_one_le_left (by positivity) one_le_two) (pow_le_pow_right₀ R1 l) (by positivity) (by positivity)
  refine ((u.smul (shut.1.const_smul t) frame (l₀.trans (by simpa using up 0)) (fun s a => (l₁ s a).trans (up 2 (by simp))) l₂).congr
    ((volume_eq ⟨p, det⟩ frame.ne g e d t).mono fun y e => (smul_comm ..).trans e)).of_le ?_
  exact le_of_eq_of_le (by simp only [← mul_assoc]; congr 5; ring) (mul_le_mul_of_nonneg_left (last R b.two) K0)

theorem rho_eq (x : Point n) : Thom.rho x = len (x.2.2 ᵥ* (of x.1)⁻¹) * len x.2.1 := by simp only [Thom.rho, Newton.βC_apply]; rfl

def cutoff (x : Point n) : ℝ := Real.smoothTransition ((1 + 1) ^ 2 - Thom.rho x ^ 2)

theorem cutoff_move {γ : Matrix (Fin n) (Fin n) ℂ} (u : IsUnit γ.det) (x) : cutoff (move 1 γ x) = cutoff x := by
  simp [cutoff, rho_eq, move, Matrix.mul_inv_rev, mul_nonsing_inv_cancel_left γ _ u]

theorem smooth_rho (hx : x ∈ dom n) : ContDiffAt ℝ ∞ (fun x => Thom.rho x ^ 2) x :=
  (Complex.reCLM.contDiff.comp_contDiffAt x (Newton.Coef.smooth (Thom.sqC Newton.βC * Thom.sqC Newton.pC) x hx)).congr_of_eventuallyEq (.of_forall fun y => by
    rw [Function.comp_apply, Thom.rho_sq, Complex.reCLM_apply, Complex.ofReal_re])

theorem smooth_cutoff (hx : x ∈ dom n) : ContDiffAt ℝ ∞ cutoff x := Real.smoothTransition.contDiff.comp_contDiffAt x (contDiffAt_const.sub (smooth_rho hx))

theorem cutoff_zero (hx : x ∈ dom n) (one : ‖x.2.1‖ = 1) (l : 3 ≤ ‖x.2.2 ᵥ* (of x.1)⁻¹‖) : cutoff =ᶠ[𝓝 x] 0 := by
  have : 3 ≤ Thom.rho x := by rw [rho_eq]; nlinarith [Polar.norm_le_len' x.2.1, Polar.norm_le_len' (x.2.2 ᵥ* (of x.1)⁻¹)]
  filter_upwards [(smooth_rho hx).continuousAt.eventually_const_lt (u := 4) (by nlinarith)] with y l
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

variable (n) in
theorem mild_cutoff : ∃ E : ℕ, ∀ B ≥ 2, ∀ x : Point n, ‖x‖ ≤ B → Sized B (of x.1) → ‖x.2.1‖ = 1 → Mild cutoff x (B ^ E) := by
  have mem : {unit} ×ˢ sphere 0 1 ×ˢ closedBall 0 3 ⊆ dom n := by rintro ⟨_, p, α⟩ ⟨rfl : _ = _, m, -⟩; exact unit_mem (by simpa using m)
  obtain ⟨T, bd⟩ := (isCompact_singleton.prod ((isCompact_sphere ..).prod (isCompact_closedBall ..))).exists_bound_of_continuousOn
    (f := fun x (i : Fin 3) => ‖iteratedFDeriv ℝ i cutoff x‖) fun x m =>
      (continuousAt_pi.2 fun i => ((smooth_cutoff (mem m)).continuousAt_iteratedFDeriv (mod_cast le_top)).norm).continuousWithinAt
  obtain ⟨E, last⟩ := pol fun B => 2 * T * ((n * B) ^ 2 * B) ^ 2
  refine ⟨E, fun B two x le s one => ?_⟩
  obtain l | l := le_total 3 ‖x.2.2 ᵥ* (of x.1)⁻¹‖
  · exact .zero (cutoff_zero ⟨norm_pos_iff.1 (one ▸ one_pos), s.1.ne_zero⟩ one l) (by positivity)
  have m : move 1 (of x.1)⁻¹ x ∈ {unit} ×ˢ sphere 0 1 ×ˢ closedBall 0 3 := by simp [move, unit, mul_nonsing_inv _ s.1, one, l]
  have : (1 : ℝ) ≤ n := mod_cast NeZero.one_le
  exact (((mild_move (by linarith) (one_le two) s.3 le).comp (g := cutoff) (a := T) ⟨eventually_of_mem (Newton.isOpen_dom.mem_nhds (mem m)) fun _ => smooth_cutoff,
    fun i k => by simpa using (pi_norm_le_iff_of_nonempty _).1 (bd _ m) ⟨i, by omega⟩⟩ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith)) (by linarith))).mono (last B two)).congr
      (.of_forall fun y => (cutoff_move s.inv.1 y).symm)

theorem exists_between (pos : 0 < δ) : ∃ E : ℕ, ∀ B ≥ 2, B ≤ B ^ E ∧ ∀ {h} {x : Point n}, Sized B h → Sized B (of x.1) → ‖x.2.1‖ = 1 →
    (∀ᶠ y in 𝓝 x, cutoff y = bump pos (0 : Fin n × Fin n → Fin n × Fin n → ℂ) (invar (move h 1 y)).2) ∨ Bounds (B ^ E) x := by
  obtain ⟨c, c3, c₁, c₂, c₃⟩ := ((eventually_ge_atTop (3 : ℝ)).and ((eventually_gt_atTop δ).and ((eventually_gt_atTop (n * n : ℝ)).and (eventually_gt_atTop (δ / 8)⁻¹)))).exists
  obtain ⟨E, last⟩ := pol fun B => B + c * (n * B)
  refine ⟨E, fun B two => ?_⟩
  replace last := last B two
  have n0 : (0 : ℝ) < n := mod_cast NeZero.pos n
  have W : 0 < n * B := by positivity
  have up : B ≤ B ^ E := by nlinarith
  refine ⟨up, fun {h x} s g one => ?_⟩
  have hx : x ∈ dom n := ⟨norm_pos_iff.1 (one ▸ one_pos), g.1.ne_zero⟩
  have right {γ : Matrix (Fin n) (Fin n) ℂ} (s : Sized B γ) (v) : ‖v ᵥ* γ‖ ≤ n * B * ‖v‖ :=
    (pi_norm_le_iff_of_nonempty _).2 fun i => (Norm.norm_dot (norm_le_pi_norm v) (s.2 · i)).trans (by linarith)
  have left {γ : Matrix (Fin n) (Fin n) ℂ} (s : Sized B γ) (v) : ‖γ *ᵥ v‖ ≤ n * B * ‖v‖ :=
    (pi_norm_le_iff_of_nonempty _).2 fun i => (Norm.norm_dot (s.2 i) (norm_le_pi_norm v)).trans (by linarith)
  have lim : Tendsto (fun y => ‖(invar (move h 1 y)).2‖) (𝓝 x) (𝓝 ‖(invar (move h 1 x)).2‖) :=
    ((Polar.contDiff_invar (k := 0)).continuous.comp (Polar.moveContinuousLinearMap₂ h 1).continuous).snd.norm.tendsto x
  obtain l | lo := le_total (n * B * ‖x.2.2‖) c⁻¹
  · have r : Thom.rho x ≤ 1 := by
      rw [rho_eq]; refine (mul_le_mul (Polar.len_le' _) (Polar.len_le' _) (Real.sqrt_nonneg _) (by positivity)).trans ?_
      grw [right g.inv, l, one, mul_one, mul_right_comm, c₂, mul_inv_le_one]
    have u (a) : ‖Polar.outerProductEntry (move h 1 x) a‖ ≤ c⁻¹ := by
      simp only [Polar.outerProductEntry, move, vecMul_one, norm_mul]; grw [norm_le_pi_norm (h *ᵥ _), norm_le_pi_norm x.2.2, left s, one, mul_one, l]
    have u : ‖(invar (move h 1 x)).2‖ ≤ c⁻¹ * 1 := (pi_norm_le_iff_of_nonempty _).2 fun a => (pi_norm_le_iff_of_nonempty _).2 fun b =>
      norm_mul_le_of_le (u a) (by rw [Complex.norm_conj]; exact (u b).trans (inv_le_one_of_one_le₀ (by linarith)))
    have : 0 ≤ Thom.rho x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    left
    filter_upwards [(smooth_rho hx).continuousAt.eventually_lt_const (u := 2) (by nlinarith),
      lim.eventually_le_const (u := δ / 8) (by linarith [inv_lt_of_inv_lt₀ (by positivity) c₃])] with y a b
    exact (Real.smoothTransition.one_of_one_le (by linarith)).trans (ContDiffBump.one_of_mem_closedBall _ (mem_closedBall_zero_iff.2 b)).symm
  obtain l | hi := le_total (c * (n * B)) ‖x.2.2‖
  · have a := right g (x.2.2 ᵥ* (of x.1)⁻¹)
    have b := left s.inv (h *ᵥ x.2.1)
    rw [vecMul_vecMul, nonsing_inv_mul _ g.1, vecMul_one] at a
    rw [mulVec_mulVec, nonsing_inv_mul _ s.1, one_mulVec, one] at b
    have u : c ≤ ‖(move h 1 x).2.1‖ * ‖(move h 1 x).2.2‖ := by simp only [move, vecMul_one]; grw [← l]; nlinarith
    left
    filter_upwards [cutoff_zero hx one (by nlinarith), lim.eventually_const_le (u := δ / 4) (by nlinarith [norm_sq_le (move h 1 x)])] with y a b
    exact a.trans (ContDiffBump.zero_of_le_dist _ (by rwa [dist_zero_right])).symm
  refine .inr ⟨by linarith, norm_prod_le_iff.2 ⟨norm_matrix.2 (g.mono up).2, norm_prod_le_iff.2 ⟨by linarith, by linarith⟩⟩, hx.2, (g.mono up).3,
    one ▸ inv_le_one_of_one_le₀ (by linarith), ?_⟩
  rw [Real.exp_neg]
  exact (inv_anti₀ (by positivity) (show c * (n * B) ≤ _ by linarith [Real.add_one_le_exp (B ^ E)])).trans (by rwa [mul_inv, mul_inv_le_iff₀' W])

end FormsAsCovers.Infinity.Exact
