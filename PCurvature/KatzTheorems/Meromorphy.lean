import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.ODE.Gronwall

namespace PCurvatureTheory.Fuchs
open Filter Topology Metric

theorem meromorphicAt_of_deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Z : ℂ → E} {N : ℕ}
    (h : ∀ᶠ t in 𝓝[≠] 0, DifferentiableAt ℂ Z t ∧ ‖t • deriv Z t‖ ≤ N * ‖Z t‖) : MeromorphicAt Z 0 := by
  obtain ⟨r, hr, hs⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall _).mem_iff.1 h
  have hZ (t : ℂ) (h0 : 0 < ‖t‖) (h1 : ‖t‖ ≤ r) : DifferentiableAt ℂ Z t ∧ ‖t • deriv Z t‖ ≤ N * ‖Z t‖ :=
    hs ⟨by simpa using h1, by simpa using h0⟩
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn (f := Z) fun t ht => by
    rw [mem_sphere_zero_iff_norm] at ht
    exact (hZ t (ht ▸ hr) ht.le).1.continuousAt.continuousWithinAt
  have key (t : ℂ) (h0 : 0 < ‖t‖) (h1 : ‖t‖ ≤ r) : ‖t‖ ^ N * ‖Z t‖ ≤ C * r ^ N := by
    obtain ⟨b, hb, e⟩ : ∃ b, 0 ≤ b ∧ ‖t‖ * Real.exp b = r :=
      ⟨Real.log (r / ‖t‖), Real.log_nonneg ((one_le_div h0).2 h1), by rw [Real.exp_log (by positivity)]; field_simp⟩
    let γ (s : ℝ) : ℂ := Real.exp (-s) • t
    have hn (s) : ‖γ s‖ = ‖t‖ * Real.exp (-s) := by rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_comm]
    have hγ (s) (hs : -b ≤ s) := hZ (γ s) (by rw [hn]; positivity) (by rw [hn, ← e]; gcongr; linarith)
    have hd (s) (hs : -b ≤ s) : HasDerivAt (Z ∘ γ) (-γ s • deriv Z (γ s)) s :=
      (hγ s hs).1.hasDerivAt.scomp s (((hasDerivAt_neg s).exp.smul_const t).congr_deriv (by rw [mul_neg_one, neg_smul]))
    have := norm_le_gronwallBound_of_norm_deriv_right_le (a := -b) (b := 0) (δ := C) (K := N) (ε := 0)
      (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt) (fun s hs => (hd s hs.1).hasDerivWithinAt)
      (hC _ (by rw [mem_sphere_zero_iff_norm, hn, neg_neg, e])) (fun s hs => by simpa using (hγ s hs.1).2) 0 ⟨by linarith, le_rfl⟩
    have : ‖Z t‖ ≤ C * Real.exp b ^ N := by simpa [gronwallBound_ε0, γ, Real.exp_nat_mul] using this
    grw [this, ← e]
    exact le_of_eq (by ring)
  refine ⟨N + 1, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (h.mono fun t ht => DifferentiableAt.fun_smul (by fun_prop) ht.1) ?_⟩
  simp only [ContinuousAt, sub_zero, zero_pow N.succ_ne_zero, zero_smul]
  refine squeeze_zero_norm' (a := fun t : ℂ => ‖t‖ * (C * r ^ N)) ?_ (by simpa using (tendsto_norm_zero (E := ℂ)).mul_const (C * r ^ N))
  filter_upwards [closedBall_mem_nhds (0 : ℂ) hr] with t ht
  obtain rfl | h0 := eq_or_ne t 0
  · simp
  rw [norm_smul, norm_pow, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (key t (by simpa) (by simpa using ht)) (norm_nonneg _)

end PCurvatureTheory.Fuchs
