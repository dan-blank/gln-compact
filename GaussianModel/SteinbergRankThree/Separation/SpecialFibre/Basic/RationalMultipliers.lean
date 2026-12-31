import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.Folner
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
namespace SteinbergRankThree.Separation
open Filter Topology MeasureTheory Metric

variable [Datum] {N : ℕ} {u f : Addr}

def reMul : RealAddress →L[ℝ] RealAddress →L[ℝ] RealAddress := LinearMap.toContinuousLinearMap
  { toFun v := reLeft (re v)
    map_add' _ _ := ContinuousLinearMap.ext fun w => (reRight (re w)).map_add ..
    map_smul' _ _ := ContinuousLinearMap.ext fun w => (reRight (re w)).map_smul .. }

@[simp] theorem re_reMul (v w) : re (reMul v w) = re v * re w := re_reLeft ..
theorem integral_mul_mem_lattice (a : u ∈ Addr.multiples 1) (b : f ∈ Addr.lattice N) : u * f ∈ Addr.lattice N :=
  ⟨mul_mem_finite u b.1, one_mul N ▸ Addr.mul_mem_multiples a b.2⟩

theorem exists_rational_near (h : N ≠ 0) (v : RealAddress) {ε : ℝ} (e : 0 < ε) : ∃ d : Dˣ, addr d ∈ Addr.multiples N ∧ ‖realPart₂ (addr d) - v‖ < ε := by
  obtain ⟨w, m⟩ := (dense_compl_singleton (0 : RealAddress)).inter_open_nonempty (ball v ε) isOpen_ball (nonempty_ball.2 e)
  obtain ⟨d, a, b, c⟩ := denseRange_addr.exists_mem_open ((Addr.isOpen_multiples h).inter
    ((isOpen_ball (x := v) (ε := ε)).inter (isOpen_compl_singleton (x := 0)) |>.preimage continuous_realPart₂₂)) ⟨re w, by simpa using m⟩
  exact ⟨.mk0 d fun z => c (by simp [z]), a, mem_ball_iff_norm.1 b⟩

theorem exists_mean_le_mul (g h : Addrˣ) : ∃ C > 0, ∃ C' > 0, ∀ f : Addr → ℝ, Continuous f → (∀ t, 0 ≤ f t) → ∀ R > 0,
    mean R f ≤ C' * mean (C * R) fun t => f (g * t * h) := by
  let A := reRight h.1 ∘L reLeft g.1
  obtain ⟨C, p, b⟩ := (reLeft g⁻¹.1 ∘L reRight h⁻¹.1).bound
  refine ⟨C, p, (|A.det| + 1) * C ^ Module.finrank ℝ RealAddress, by positivity, fun f c z R q => ?_⟩
  have k : ∫ x in closedBall 0 R, f (re x) ≤ ∫ x in A '' closedBall 0 (C * R), f (re x) :=
    setIntegral_mono_set ((c.comp continuous_re).continuousOn.integrableOn_compact ((isCompact_closedBall ..).image A.continuous)) (.of_forall fun _ => z _) <|
      .of_forall fun x m => ⟨_, mem_closedBall_zero_iff.2 ((b x).trans (by grw [mem_closedBall_zero_iff.1 m])), by simp [A]⟩
  rw [integral_image_eq_integral_abs_det_fderiv_smul _ measurableSet_closedBall (fun _ _ => A.hasFDerivWithinAt)
    fun x _ y _ e => re_injective (by simpa [A] using congrArg re e), integral_smul] at k
  simp only [show ∀ x, re (A x) = g * re x * h by simp [A]] at k
  have v := ballVolume_pos q
  have i : 0 ≤ ∫ x in closedBall 0 (C * R), f (g * re x * h) := integral_nonneg fun _ => z _
  grw [mean_eq_div_zero q, mean_eq_div_zero (mul_pos p q), k, show ballVolume (C * R) = C ^ Module.finrank ℝ RealAddress * ballVolume R by simp only [ballVolume]; ring,
    mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity), ← mul_div_assoc, smul_eq_mul]
  gcongr; simp

end SteinbergRankThree.Separation
