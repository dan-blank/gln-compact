import Mathlib
import ZilberPink.Modular.ConvergentSeries.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.B.BAsm

open scoped NNReal ENNReal Topology
open Filter ZilberPinkModular.B

noncomputable section

theorem coeff_eq' {σ : Type} (α : σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.coeff α f = f α := rfl

theorem analyticAt_of_map_add_of_map_smul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (hadd : ∀ x y, L (x + y) = L x + L y) (hsmul : ∀ (c : ℂ) x, L (c • x) = c • L x) (x : E) :
    AnalyticAt ℂ L x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := L, map_add' := hadd, map_smul' := hsmul } : E →ₗ[ℂ] F)).analyticAt x

theorem tendsto_lin {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (hadd : ∀ x y, L (x + y) = L x + L y) (hsmul : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    Tendsto L (𝓝 0) (𝓝 0) := by
  have h0 : L 0 = 0 := by simpa using hsmul 0 0
  have := (analyticAt_of_map_add_of_map_smul L hadd hsmul 0).continuousAt.tendsto
  rwa [h0] at this

theorem exists_le_all {ι : Type} [Fintype ι] (F : ι → ℝ≥0) (hF : ∀ i, 0 < F i) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ i, δ ≤ F i := by
  refine ⟨(1 + ∑ i, (F i)⁻¹)⁻¹, inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos zero_le),
    fun i => ?_⟩
  have h1 : (F i)⁻¹ ≤ 1 + ∑ j, (F j)⁻¹ :=
    le_add_left (Finset.single_le_sum (f := fun j => (F j)⁻¹) (fun j _ => zero_le)
      (Finset.mem_univ i))
  have h2 := inv_anti₀ (inv_pos.mpr (hF i)) h1
  rwa [inv_inv] at h2

theorem convergentSeries_const_fam (hB1c : B1c) {σ : Type} [Fintype σ] {ι : Type} [Fintype ι]
    (F : ι → MvPowerSeries σ ℂ) (hF : ∀ i, F i ∈ ConvergentSeries σ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ δ' : ℝ≥0, δ' ≤ δ → ∀ i, wnorm (fun _ => δ') (F i) < ⊤ := by
  simp only [ConvergentSeries, Set.mem_setOf_eq] at hF
  choose ρ hρ hfin using hF
  obtain ⟨δ, hδ, hle⟩ := exists_le_all (fun p : ι × σ => ρ p.1 p.2) (fun p => hρ p.1 p.2)
  exact ⟨δ, hδ, fun δ' hδ' i => lt_of_le_of_lt
    (hB1c σ _ _ (fun j => hδ'.trans (hle (i, j))) (F i)) (hfin i)⟩

theorem convergentSeries_of_const {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) {f : MvPowerSeries σ ℂ}
    (h : wnorm (fun _ => δ) f < ⊤) : f ∈ ConvergentSeries σ := ⟨fun _ => δ, fun _ => hδ, h⟩

theorem b2c (hB2a : B2a) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ Bρ ρ) (hg : g ∈ Bρ ρ) :
    HasSum (fun α => MvPowerSeries.coeff α f • monoidMonomial y α) (ev f y) ∧
      ‖ev f y‖ ≤ (wnorm ρ f).toReal ∧ ev (f + g) y = ev f y + ev g y ∧
      ev (f * g) y = ev f y * ev g y ∧ ev (1 : MvPowerSeries σ ℂ) y = 1 ∧
      ∀ c : ℂ, ev (c • f) y = c * ev f y :=
  hB2a σ ℂ (by simp) ρ y hy f hf g hg

theorem mem_add (hB1a : B1a) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ Bρ ρ) (hg : g ∈ Bρ ρ) : f + g ∈ Bρ ρ :=
  lt_of_le_of_lt (hB1a σ ρ f g 0).1 (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

theorem mem_smul (hB1a : B1a) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f : MvPowerSeries σ ℂ}
    (c : ℂ) (hf : f ∈ Bρ ρ) : c • f ∈ Bρ ρ := by
  show wnorm ρ (c • f) < ⊤
  rw [(hB1a σ ρ f f c).2.1]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf

theorem sub_eq' {σ : Type} (f g : MvPowerSeries σ ℂ) : f - g = f + (-1 : ℂ) • g := by
  rw [neg_one_smul, sub_eq_add_neg]

theorem mem_sub (hB1a : B1a) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ Bρ ρ) (hg : g ∈ Bρ ρ) : f - g ∈ Bρ ρ := by
  rw [sub_eq']; exact mem_add hB1a hf (mem_smul hB1a _ hg)

theorem mem_mul (hB1b : B1b) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ Bρ ρ) (hg : g ∈ Bρ ρ) : f * g ∈ Bρ ρ :=
  lt_of_le_of_lt (hB1b σ ρ f g) (ENNReal.mul_lt_top hf hg)

theorem monomial_at_zero_eq_ite {σ : Type} [Fintype σ] (α : σ →₀ ℕ) :
    monoidMonomial (0 : σ → ℂ) α = if α = 0 then 1 else 0 := by
  unfold monoidMonomial
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hc; push Not at hc; exact h (Finsupp.ext fun i => by simpa using hc i)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

theorem ev_at_zero {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) :
    ev f 0 = MvPowerSeries.coeff 0 f := by
  unfold ev evA
  rw [tsum_eq_single 0]
  · simp [monomial_at_zero_eq_ite]
  · intro b hb; simp [monomial_at_zero_eq_ite, hb]

theorem ev_monomial {σ : Type} [Fintype σ] (α : σ →₀ ℕ) (y : σ → ℂ) :
    ev (MvPowerSeries.monomial α (1 : ℂ)) y = monoidMonomial y α := by
  classical
  unfold ev evA
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem wnorm_monomial {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    wnorm ρ (MvPowerSeries.monomial α (1 : ℂ)) = wt ρ α := by
  classical
  unfold wnorm
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem analyticAt_ev_of_mem_convergentSeries (hB2' : B2') {σ : Type} [Fintype σ] {f : MvPowerSeries σ ℂ} (hf : f ∈ ConvergentSeries σ) :
    AnalyticAt ℂ (ev f) 0 :=
  (hB2' σ (ev f)).mpr ⟨f, hf, EventuallyEq.rfl⟩

theorem ev_small {E : Type} [NormedAddCommGroup E] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : E), ‖w‖ < ε := by
  have : Tendsto (fun w : E => ‖w‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : E))
  exact this.eventually (gt_mem_nhds hε)

theorem wt_ne_top {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (β : σ →₀ ℕ) : wt ρ β ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem lt_top_of_mul {a b : ℝ≥0∞} (h : a * b < ⊤) (hb : b ≠ 0) : a < ⊤ := by
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_mul hb] at h
  exact lt_irrefl _ h

def ptO {Y : Type} (u : ℂ) : Option Y → ℂ := fun o => o.elim u fun _ => 0

def eNone {Y : Type} (k : Unit →₀ ℕ) : Option Y →₀ ℕ := Finsupp.single none (k ())

def qSer {Y : Type} (P : MvPowerSeries (Option Y) ℂ) : MvPowerSeries Unit ℂ :=
  fun k => P (eNone k)

theorem eNone_inj {Y : Type} : Function.Injective (eNone (Y := Y)) := by
  intro k k' h
  have h1 : k () = k' () := by simpa [eNone] using DFunLike.congr_fun h none
  exact Finsupp.ext fun u => by cases u; exact h1

theorem monomial_ptO_eq {Y : Type} [Fintype Y] (u : ℂ) (k : Unit →₀ ℕ) :
    monoidMonomial (ptO (Y := Y) u) (eNone k) = u ^ (k ()) := by
  simp [monoidMonomial, Fintype.prod_option, ptO, eNone, Finsupp.single_apply]

theorem monomial_unit_eq_pow (v : Unit → ℂ) (k : Unit →₀ ℕ) : monoidMonomial v k = v () ^ (k ()) := by
  simp [monoidMonomial]

theorem ev_q {Y : Type} [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (u : ℂ) :
    ev P (ptO u) = ev (qSer P) (fun _ => u) := by
  unfold ev evA
  rw [← (eNone_inj (Y := Y)).tsum_eq (f := fun α => MvPowerSeries.coeff α P • monoidMonomial (ptO u) α)]
  · refine tsum_congr fun k => ?_
    simp only [coeff_eq', qSer, monomial_ptO_eq, monomial_unit_eq_pow]
  · intro α hα
    rw [Function.mem_support] at hα
    have hx : monoidMonomial (ptO u) α ≠ 0 := fun h => hα (by simp only [h, smul_zero])
    have hz : ∀ y, α (some y) = 0 := by
      intro y; by_contra hy
      apply hx; unfold monoidMonomial
      exact Finset.prod_eq_zero (Finset.mem_univ (some y)) (by simp [ptO, zero_pow hy])
    refine ⟨Finsupp.single () (α none), ?_⟩
    ext o; rcases o with _ | y
    · simp [eNone]
    · simp [eNone, hz y]

theorem wt_eNone {Y : Type} [Fintype Y] (ρ : ℝ≥0) (k : Unit →₀ ℕ) :
    wt (fun _ : Option Y => ρ) (eNone k) = wt (fun _ => ρ) k := by
  simp [wt, Fintype.prod_option, eNone, Finsupp.single_apply]

theorem wnorm_qSer_le {Y : Type} [Fintype Y] (ρ : ℝ≥0) (P : MvPowerSeries (Option Y) ℂ) :
    wnorm (fun _ => ρ) (qSer P) ≤ wnorm (fun _ => ρ) P := by
  unfold wnorm
  have := ENNReal.tsum_comp_le_tsum_of_injective (eNone_inj (Y := Y))
    (fun α => (‖MvPowerSeries.coeff α P‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
  simp only [wt_eNone] at this
  exact this

theorem coeff_of_order (hB1b : B1b) (hB1c : B1c) (hB2a : B2a) (hB2' : B2') (hConvergentSeriesIdentity : ConvergentSeriesIdentity)
    {Y : Type} [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ) (Ps : MvPowerSeries (Option Y) ℂ)
    (hPs : Ps ∈ ConvergentSeries (Option Y)) (hPe : P =ᶠ[𝓝 0] ev Ps) (hP : AnalyticAt ℂ P 0)
    (hord : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞)) :
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) Ps = 0) ∧
      MvPowerSeries.coeff (Finsupp.single none μ) Ps ≠ 0 := by
  classical
  have hlin : Tendsto (ptO (Y := Y)) (𝓝 0) (𝓝 0) :=
    tendsto_lin _ (fun x y => by funext o; rcases o with _ | y <;> simp [ptO])
      (fun c x => by funext o; rcases o with _ | y <;> simp [ptO])
  have hPu : AnalyticAt ℂ (fun u : ℂ => P (ptO u)) 0 :=
    AnalyticAt.comp (g := P) (f := ptO) (x := 0)
      (by have h0 : ptO (Y := Y) 0 = 0 := (by funext o; rcases o with _ | y <;> rfl)
          rw [h0]; exact hP)
      (analyticAt_of_map_add_of_map_smul _ (fun x y => by funext o; rcases o with _ | y <;> simp [ptO])
        (fun c x => by funext o; rcases o with _ | y <;> simp [ptO]) 0)
  obtain ⟨g, hg, hg0, hge⟩ := (hPu.analyticOrderAt_eq_natCast).mp hord
  have hunit : Tendsto (fun v : Unit → ℂ => v ()) (𝓝 0) (𝓝 0) :=
    tendsto_lin _ (fun _ _ => rfl) (fun _ _ => rfl)
  have hG : AnalyticAt ℂ (fun v : Unit → ℂ => g (v ())) 0 :=
    AnalyticAt.comp (g := g) (f := fun v : Unit → ℂ => v ()) (x := 0) hg
      (analyticAt_of_map_add_of_map_smul _ (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨gt, hgt, hgte⟩ := (hB2' Unit _).mp hG
  obtain ⟨ρ₁, hρ₁, hρ₁fin⟩ := convergentSeries_const_fam hB1c (fun _ : Unit => gt) (fun _ => hgt)
  have hgtB : gt ∈ Bρ (fun _ : Unit => ρ₁) := hρ₁fin ρ₁ le_rfl ()
  set Xμ : MvPowerSeries Unit ℂ := MvPowerSeries.monomial (Finsupp.single () μ) (1 : ℂ) with hXμ
  have hXB : Xμ ∈ Bρ (fun _ : Unit => ρ₁) := by
    show wnorm _ Xμ < ⊤
    rw [hXμ, wnorm_monomial]; exact lt_top_iff_ne_top.mpr (wt_ne_top _ _)
  have hprodB := mem_mul hB1b hXB hgtB
  have hq : qSer Ps ∈ ConvergentSeries Unit := by
    obtain ⟨ρ₂, hρ₂, hρ₂fin⟩ := convergentSeries_const_fam hB1c (fun _ : Unit => Ps) (fun _ => hPs)
    exact convergentSeries_of_const hρ₂ (lt_of_le_of_lt (wnorm_qSer_le ρ₂ Ps) (hρ₂fin ρ₂ le_rfl ()))
  have heq : qSer Ps = Xμ * gt := by
    refine hConvergentSeriesIdentity _ hq _ (convergentSeries_of_const hρ₁ hprodB) ?_
    have h1 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (ptO (v ())) = ev Ps (ptO (v ())) :=
      (hlin.comp hunit).eventually hPe
    have h2 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (ptO (v ())) = (v () - 0) ^ μ • g (v ()) :=
      hunit.eventually hge
    filter_upwards [h1, h2, hgte, ev_small (E := Unit → ℂ) (ρ₁ : ℝ) (by exact_mod_cast hρ₁)]
      with v hv1 hv2 hv3 hv4
    have hvv : (fun _ : Unit => v ()) = v := by funext u; cases u; rfl
    have hy : ∀ i, ‖v i‖ ≤ ((fun _ : Unit => ρ₁) i : ℝ) := fun i => (norm_le_pi_norm v i).trans hv4.le
    rw [(b2c hB2a hy hXB hgtB).2.2.2.1, hXμ, ev_monomial, monomial_unit_eq_pow, ← hvv, ← ev_q, ← hv1, hv2]
    simp only [sub_zero, smul_eq_mul, Finsupp.single_eq_same]
    rw [hvv, ← hv3]
  have hc : ∀ k, MvPowerSeries.coeff (Finsupp.single none k) Ps =
      MvPowerSeries.coeff (Finsupp.single () k) (Xμ * gt) := by
    intro k; rw [← heq]
    show Ps (Finsupp.single none k) = Ps (eNone (Finsupp.single () k))
    simp [eNone]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hc, hXμ, MvPowerSeries.coeff_monomial_mul, if_neg]
    rw [Finsupp.single_le_iff]; simpa using hk
  · rw [hc, hXμ, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
      ← ev_at_zero, ← hgte.self_of_nhds]
    exact hg0

def optionExponent {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) : Option Y →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun o => o.elim i fun y => γ y)

theorem optionExponent_apply {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) (o : Option Y) :
    optionExponent γ i o = o.elim i fun y => γ y := rfl

def CoeffSeriesInFirstVar {Y : Type} [Fintype Y] (R : MvPowerSeries (Option Y) ℂ) (i : ℕ) : MvPowerSeries Y ℂ :=
  fun γ => R (optionExponent γ i)

theorem optionExponent_injective {Y : Type} [Fintype Y] (i : ℕ) : Function.Injective fun γ : Y →₀ ℕ => optionExponent γ i := by
  intro γ γ' h
  exact Finsupp.ext fun y => by simpa [optionExponent_apply] using DFunLike.congr_fun h (some y)

theorem wt_optionExponent {Y : Type} [Fintype Y] (ρ : ℝ≥0) (γ : Y →₀ ℕ) (i : ℕ) :
    wt (fun _ : Option Y => ρ) (optionExponent γ i) = (ρ : ℝ≥0∞) ^ i * wt (fun _ => ρ) γ := by
  simp [wt, Fintype.prod_option, optionExponent_apply]

theorem monomial_extO_eq_pow_mul {Y : Type} [Fintype Y] (w : Option Y → ℂ) (γ : Y →₀ ℕ) (i : ℕ) :
    monoidMonomial w (optionExponent γ i) = w none ^ i * monoidMonomial (fun y => w (some y)) γ := by
  simp [monoidMonomial, Fintype.prod_option, optionExponent_apply]

theorem coeffSeriesInFirstVar_mem {Y : Type} [Fintype Y] {ρ : ℝ≥0} (hρ : 0 < ρ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : R ∈ Bρ (fun _ => ρ)) (i : ℕ) : CoeffSeriesInFirstVar R i ∈ Bρ (fun _ => ρ) := by
  have h1 : (ρ : ℝ≥0∞) ^ i * wnorm (fun _ => ρ) (CoeffSeriesInFirstVar R i) ≤ wnorm (fun _ => ρ) R := by
    unfold wnorm
    rw [← ENNReal.tsum_mul_left]
    have := ENNReal.tsum_comp_le_tsum_of_injective (optionExponent_injective (Y := Y) i)
      (fun α => (‖MvPowerSeries.coeff α R‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
    simp only [wt_optionExponent] at this
    refine le_trans (le_of_eq (tsum_congr fun γ => ?_)) this
    simp only [coeff_eq', CoeffSeriesInFirstVar]; ring
  have h2 : wnorm (fun _ => ρ) (CoeffSeriesInFirstVar R i) * (ρ : ℝ≥0∞) ^ i < ⊤ := by
    rw [mul_comm]; exact lt_of_le_of_lt h1 hR
  exact lt_top_of_mul h2 (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hρ.ne'))

theorem ev_decomp {Y : Type} [Fintype Y] (μ : ℕ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α R = 0) (w : Option Y → ℂ)
    (hs : ∀ i : Fin μ, HasSum (fun γ => MvPowerSeries.coeff γ (CoeffSeriesInFirstVar R i) • monoidMonomial (fun y => w (some y)) γ)
      (ev (CoeffSeriesInFirstVar R i) (fun y => w (some y)))) :
    ev R w = ∑ i : Fin μ, ev (CoeffSeriesInFirstVar R i) (fun y => w (some y)) * w none ^ (i : ℕ) := by
  classical
  let F : Fin μ → (Option Y →₀ ℕ) → ℂ := fun i α =>
    if α none = (i : ℕ) then MvPowerSeries.coeff α R • monoidMonomial w α else 0
  have hF : ∀ i : Fin μ, HasSum (F i) (ev (CoeffSeriesInFirstVar R i) (fun y => w (some y)) * w none ^ (i : ℕ)) := by
    intro i
    rw [← (optionExponent_injective (Y := Y) i).hasSum_iff]
    · have hfun : (F i ∘ fun γ => optionExponent γ i) = fun γ =>
          (MvPowerSeries.coeff γ (CoeffSeriesInFirstVar R i) • monoidMonomial (fun y => w (some y)) γ) * w none ^ (i : ℕ) := by
        funext γ
        simp only [F, Function.comp_apply, optionExponent_apply, Option.elim_none, if_true, coeff_eq', CoeffSeriesInFirstVar,
          monomial_extO_eq_pow_mul, smul_eq_mul]
        ring
      rw [hfun]; exact (hs i).mul_right _
    · intro α hα
      simp only [F]
      split_ifs with h
      · exact absurd ⟨Finsupp.equivFunOnFinite.symm (fun y => α (some y)),
          Finsupp.ext fun o => by rcases o with _ | y <;> simp [optionExponent_apply, h]⟩ hα
      · rfl
  have hall := hasSum_sum (s := Finset.univ) fun i _ => hF i
  unfold ev evA at *
  rw [← hall.tsum_eq]
  refine tsum_congr fun α => ?_
  by_cases hα : α none < μ
  · rw [Finset.sum_eq_single ⟨α none, hα⟩]
    · simp [F]
    · intro j _ hj
      simp only [F]
      rw [if_neg]
      intro h; apply hj; exact Fin.ext h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hR α (not_lt.mp hα), zero_smul]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    simp only [F]
    rw [if_neg]
    intro h; exact hα (h ▸ j.isLt)

theorem weierstrass_division_of (hB1a : B1a) (hB1b : B1b) (hB1c : B1c) (hB2a : B2a) (hB2' : B2') (hConvergentSeriesIdentity : ConvergentSeriesIdentity)
    (hB5b : B5b) : ZilberPinkModular.F.WeierstrassDivision := by
  intro Y _ P μ hP hord f hf
  classical
  obtain ⟨Ps, hPs, hPe⟩ := (hB2' _ P).mp hP
  obtain ⟨fs, hfs, hfe⟩ := (hB2' _ f).mp hf
  obtain ⟨hk, hμ⟩ := coeff_of_order hB1b hB1c hB2a hB2' hConvergentSeriesIdentity P μ Ps hPs hPe hP hord
  obtain ⟨h, hh, hR⟩ := hB5b Y Ps μ hPs hk hμ fs hfs
  obtain ⟨ρ, hρ, hρfin⟩ := convergentSeries_const_fam hB1c ![Ps, fs, h]
    (fun i => by fin_cases i <;> simpa using ‹_›)
  have hPB : Ps ∈ Bρ (fun _ => ρ) := by show wnorm _ _ < ⊤; simpa using hρfin ρ le_rfl 0
  have hfB : fs ∈ Bρ (fun _ => ρ) := by show wnorm _ _ < ⊤; simpa using hρfin ρ le_rfl 1
  have hhB : h ∈ Bρ (fun _ => ρ) := by show wnorm _ _ < ⊤; simpa using hρfin ρ le_rfl 2
  set R := fs - h * Ps with hRdef
  have hhP : h * Ps ∈ Bρ (fun _ => ρ) := mem_mul hB1b hhB hPB
  have hRB : R ∈ Bρ (fun _ => ρ) := mem_sub hB1a hfB hhP
  refine ⟨ev h, fun i => ev (CoeffSeriesInFirstVar R i), analyticAt_ev_of_mem_convergentSeries hB2' hh,
    fun i => analyticAt_ev_of_mem_convergentSeries hB2' (convergentSeries_of_const hρ (coeffSeriesInFirstVar_mem hρ R hRB i)), ?_⟩
  filter_upwards [hPe, hfe, ev_small (E := Option Y → ℂ) (ρ : ℝ) (by exact_mod_cast hρ)]
    with w hw1 hw2 hw3
  have hy : ∀ o, ‖w o‖ ≤ ((fun _ : Option Y => ρ) o : ℝ) := fun o => (norm_le_pi_norm w o).trans hw3.le
  have hy' : ∀ y, ‖w (some y)‖ ≤ ((fun _ : Y => ρ) y : ℝ) := fun y => hy (some y)
  have hdec := ev_decomp μ R hR w
    (fun i => (b2c hB2a hy' (coeffSeriesInFirstVar_mem hρ R hRB i) (coeffSeriesInFirstVar_mem hρ R hRB i)).1)
  have hfs' : fs = R + h * Ps := (sub_add_cancel fs (h * Ps)).symm
  rw [hw2, hfs', (b2c hB2a hy hRB hhP).2.2.1, (b2c hB2a hy hhB hPB).2.2.2.1, hdec, hw1]
  ring

end

end ZilberPinkModular.B.BAsm
