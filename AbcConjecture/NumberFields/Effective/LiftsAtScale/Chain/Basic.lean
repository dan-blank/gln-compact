module
public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages
public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.Sizes
import AbcConjecture.Foundations.Places.Words
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Chain.NumericalBounds
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Statement
public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.Basic

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Chain
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}
namespace Large
variable {s : Sc} (h : AbcNumberFields.LiftsT.Large s)
include h
theorem _root_.AbcNumberFields.LiftsT.Large.lN : (s.lN : ℝ) = s.lam := Real.coe_toNNReal _ h.lam_pos.le
theorem _root_.AbcNumberFields.LiftsT.Large.eta_le : 0 < (AbcNumberFields.LiftsT.eta s) ∧ (AbcNumberFields.LiftsT.eta s) ≤ 1 := ⟨h.scaleError_pos 2, h.er_le_er_of_le (Nat.zero_le 2)⟩
theorem _root_.AbcNumberFields.LiftsT.Large.hiN_le_two_mul_lam : (hiN (AbcNumberFields.LiftsT.eta s) s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.eta_le
  have := h.lam_pos
  rw [hiN, hi, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
theorem _root_.AbcNumberFields.LiftsT.Large.wd_le : wd (AbcNumberFields.LiftsT.eta s) ≤ (AbcNumberFields.LiftsT.eta s) := by
  obtain ⟨h₀, h₁⟩ := h.eta_le
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end Large
def _root_.AbcNumberFields.LiftsT.Small (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ (AbcNumberFields.LiftsT.tt s) ^ 2
theorem _root_.AbcNumberFields.LiftsT.eventually_fit_coord_atScale (n : ℕ) (h₀ : 10 ≤ C₀)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ k l, 1 ≤ k →
    Fit s n C₀ (iv (coord (s.sz n C₀ k) l)) := by
  filter_upwards [AbcNumberFields.LiftsT.eventually_fit_of_uniform_atScale n (C₀ := C₀) (by omega),
    AbcNumberFields.LiftsT.ev_base_Chain n (C₀ := C₀) (by omega)] with s hfit hb k l hk
  refine hfit _ _ (le_trans ?_ (sz_mono hb hk)) (unif_name (s.two_le_sz n C₀ k) l)
  simp [Sc.sz]
theorem _root_.AbcNumberFields.LiftsT.ev_hat_name (n : ℕ) (h₀ : 10 ≤ C₀)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ k l, 1 ≤ k → ∀ p : PrimeWindow₂ C₀ s.J,
    ∃ E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n), Hat s E (iv (coord (s.sz n C₀ k) l)) := by
  filter_upwards [AbcNumberFields.LiftsT.eventually_fit_coord_atScale n h₀,
    AbcNumberFields.LiftsT.Fit_hat] with s hfit hat k l hk using hat (hfit k l hk)
theorem _root_.AbcNumberFields.LiftsT.ev_nrm_G (n : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p}
    (T : Tower W n s.lam (AbcNumberFields.LiftsT.eta s)), ∀ j ≤ n, ∀ E, Unif E → nrm (T.G j E) ≤ 1 := by
  filter_upwards [AbcNumberFields.LiftsT.ev_large,
    AbcNumberFields.LiftsT.eventually_mul_pow_mul_er_le_atScale n 0 0 (AbcNumberFields.LiftsT.T_self (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (nrm_nonneg _), (T.G_nrm j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * wd (AbcNumberFields.LiftsT.eta s) ≤ j * (AbcNumberFields.LiftsT.er s) 2 := mul_le_mul_of_nonneg_left hs.wd_le (Nat.cast_nonneg _)
    _ ≤ n * (AbcNumberFields.LiftsT.er s) 1 := mul_le_mul hj' (hs.er_le_er_of_le one_le_two) (hs.scaleError_pos _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [AbcNumberFields.LiftsT.er] using hn
variable (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.AbcNumberFields.LiftsT.eventually_exists_rat_approx_boxSum_smul_FZ_atScale (c : ℕ)
    [AbcNumberFields.LiftsT.Bd (C : ℝ)] (hbe0 : 3 * c + 10 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ {q : ℕ} [NeZero q] (W : NameSampleSpace → ZMod q) (u : A.M.F) (R D : ℝ),
    Unif W → AbcNumberFields.LiftsT.Small s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * (AbcNumberFields.LiftsT.tt s) ^ 2 + 1) (D + s.lam ^ C') ∧ nrm v ≤ nrm u + s.lam * (AbcNumberFields.LiftsT.tt s) / 20 + 2 ∧
      Most (s.ti 1) fun p : PrimeWindow₂ C₀ s.J => dist (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 u ⊞₂ s.lN • FZ (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, eqn1, hF⟩ := AbcNumberFields.LiftsT.op_F hA 1 (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  obtain ⟨C₂, eqn2, hbox⟩ := AbcNumberFields.LiftsT.op_box hA h₀ (c + 2) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [AbcNumberFields.LiftsT.ev_large,
    hF,
    hbox,
    AbcNumberFields.LiftsT.ev_J 1 (C₁ + 1) (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))] with s hs hF hbox hJ q _ W u R D hW hq hu hR hD
  clear hbe0 eqn1 eqn2
  have hH : 400 * H W ≤ (AbcNumberFields.LiftsT.tt s) ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hFrattiniAvoidField, hFnear⟩ := hF W hW.1 (by linarith [H_nonneg W])
  have hlF := hFrattiniAvoidField.smul hA s.lN
  rw [hs.lN, ← pow_succ'] at hlF
  have hl := hs.lam_pos
  have ht := hs.t_pos
  obtain ⟨v, hv, near, red⟩ := hbox u _ _ _ _ _ hu hlF (hR.trans (hs.pow_le (by omega)))
    (by linarith [hs.lam_t_sq, hs.pow_le (show 2 ≤ c + 2 by omega), show 0 < s.lam * (AbcNumberFields.LiftsT.tt s) ^ 2 by positivity])
    (hD.trans (hs.J_le_cube)) (by linarith [hs.J_le_cube])
  refine ⟨v, hv.mono le_rfl ?_, ?_, red.mono (hs.ti_le_ti_of_le (by omega)) fun p hp => ?_⟩
  · linarith [hs.pow_add_le (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have hFW : nrm (FZ A.toLeveledPartitionPartyModel W) ≤ (AbcNumberFields.LiftsT.tt s) / 20 :=
      abs_le_of_sq_le_sq' (by rw [norm_sq_varFiltration hW.1]; linarith) (by positivity) |>.2
    have hlnrm : nrm (s.lN • F) ≤ s.lam * ((AbcNumberFields.LiftsT.tt s) / 20 + s.ti 1) := by
      rw [nrm_smul, hs.lN]
      gcongr
      linarith [nrm_le_add_dist F (FZ A.toLeveledPartitionPartyModel W)]
    linarith [nrm_le_add_dist v (u ⊞₂ s.lN • F), nrm_box_le u (s.lN • F), hs.invPowT_le_one (c + 2), hs.lam_mul_ti_one]
  · have hred : dist (A.reduceFiltration p.1 (s.lN • F)) (s.lN • FZ (A.res p.1) W) ≤ 1 := by
      rw [Arith.reduceFil_smul, HCone.dist_smul, hs.lN, ← reduction_varFiltration p.1 hW.1, ← hs.lam_mul_ti_one]
      gcongr
      exact (lipschitz_dist_reduction_le p.1 _ _).trans hFnear
    have := dist_box (A.reduceFiltration p.1 u) (A.reduceFiltration p.1 (s.lN • F)) (A.reduceFiltration p.1 u) (s.lN • FZ (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 u ⊞₂ A.reduceFiltration p.1 (s.lN • F))
      (A.reduceFiltration p.1 u ⊞₂ s.lN • FZ (A.res p.1) W), hs.invPowT_le_one (c + 2)]
end AbcFoundations.JetTheory.Chain
