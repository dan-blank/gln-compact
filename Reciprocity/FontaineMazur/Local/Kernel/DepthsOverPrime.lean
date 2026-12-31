import Reciprocity.FontaineMazur.Local.Kernel.Germs

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Kernel

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {G : Ground Λ} {V : Places P law} {Q Q' : Form K} {κ : (Pt K → ℝ) → Λ} {f : Pt K → ℝ}

open Germs

theorem Germs.isDivisor_block {A : Set ℝ} {a : ℝ} (m : MeasurableSet A) (b : Bornology.IsBounded A) (ha : 0 ≤ a) :
    BaseCurve.IsDivisor (A.indicator fun _ => a) :=
  ⟨indicator_nonneg fun _ _ => ha, (integrable_indicator_iff m).2 (integrableOn_const b.measure_lt_top.ne)⟩

theorem Germs.below_block {A : Set ℝ} {a : ℝ} (mem : A ∈ 𝓝 0) (pos : 0 < a) :
    ∀ᶠ ξ in germs Q, ξ ≤ base (A.indicator fun _ => a) :=
  below (base_nonneg (indicator_nonneg fun _ _ => pos.le)) pos <| by
    filter_upwards [(Pt.continuous_u.tendsto (1 : Pt K)).eventually_mem mem] with x hx
    simp [hx]

namespace IsKernel

variable (h : IsKernel G V Q κ)
include h

theorem fermat (hf : Off f) {p j : ℕ} (hp : p.Prime) (hj : 0 < j) {a : ℝ} (le : ∀ k, a ≤ f ⟨j * log p, k⟩) :
    a • P p ≤ κ f := by
  have lim : Tendsto (fun b : ℝ => b • P p) (𝓝[<] a) (𝓝 (a • P p)) :=
    (Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto lim (eventually_nhdsWithin_of_forall fun b (lt : b < a) => ?_)
  rcases le_or_gt b 0 with neg | pos
  · exact (smul_nonpos_of_nonpos_of_nonneg neg (P.nonneg p)).trans (h.nonneg hf)
  obtain ⟨m, bm, ma⟩ := exists_between lt
  have t0 : 0 < (m - b) / 2 := by linarith
  have := hf.continuous
  have big : ∀ᶠ u : ℝ in 𝓝 0, ∀ k ∈ (univ : Set K), m < f ⟨u + j * log p, k⟩ :=
    isCompact_univ.eventually_forall_of_forall_eventually fun k _ =>
      ContinuousAt.eventually_lt (by fun_prop) (Continuous.continuousAt (by fun_prop)) (by simpa using ma.trans_le (le k))
  have room : ∀ᶠ u : ℝ in 𝓝 0, (m - b) / 2 + b / exp u < m :=
    ContinuousAt.eventually_lt (by fun_prop (disch := positivity)) (by fun_prop) (by simp; linarith)
  obtain ⟨r, r0, H⟩ := Metric.eventually_nhds_iff.1 (big.and room)
  have hA := isDivisor_block (A := Metric.ball (j * log p) r) measurableSet_ball Metric.isBounded_ball (pos.trans bm).le
  have hB := isDivisor_block (A := Metric.ball 0 r) measurableSet_ball Metric.isBounded_ball t0.le
  refine le_of_below h hf hB.base (below_block (Metric.ball_mem_nhds _ r0) t0) (smul_nonneg pos.le (P.nonneg p))
    (frequently h (.of_forall fun d S hS => ?_))
  have key := hS.fermat_base (L := 0) (j := j) hp ⟨le_rfl, integrable_zero ..⟩ hA hB (by omega) pos fun u hu => by
    have mem := mem_of_indicator_ne_zero hu.ne'
    rw [indicator_of_mem mem, indicator_of_mem (by simpa using mem),
      min_eq_left (exp_le_exp.2 (le_add_of_nonneg_right (by positivity)))]
    exact (H mem).2.le
  rw [zero_add, zero_add] at key
  refine (Bundle.Sub.red_mono (hS.anti hA.base hf.isDivisor fun x => ?_) _).trans key
  refine indicator_apply_le' (fun mem => ?_) fun _ => hf.nonneg x
  simpa using ((@H (x.u - j * log p) (by simpa [Real.dist_eq] using mem)).1 x.sheet trivial).le

end IsKernel

end FontaineMazurTheory.Local.Kernel
