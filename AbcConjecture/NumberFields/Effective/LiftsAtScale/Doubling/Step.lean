module
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Fiber
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.LocalPeriod
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Doubling.Fiber
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.DoublingStep

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.AbcNumberFields.LiftsT.atSize_mono {s : Sc} {𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : AbcNumberFields.LiftsT.AtSize d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : AbcNumberFields.LiftsT.AtSize d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.AbcNumberFields.LiftsT.transport
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) x (y : A.M.F) (L : NameSampleSpace → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ ShiftLe (x p) (FZ (𝒮 p).W)) → s.Del n C₀ ≤ z → HasSize s.J z L → IsRat d y ((AbcNumberFields.LiftsT.tt s) + 1) D →
    AbcNumberFields.LiftsT.IsLift 𝒮 ς e y x L → ς ≤ ε → e + s.ti 1 ≤ ε → AbcNumberFields.LiftsT.AtSize d 𝒮 x z ε D := by
  filter_upwards [AbcNumberFields.LiftsT.lift_near (A := A) (n := n) h₀ 1 (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_fit_of_hasSize_atScale n (C₀ := C₀) (by omega)]
    with s near fit 𝒮 x y L z ς e ε D hx hz hL hy hl hς he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (near 𝒮 ς e _ x _ L' hx (fit z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.loc g)).mono hς he⟩
theorem _root_.AbcNumberFields.LiftsT.remove_Y (C₁ : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] [AbcNumberFields.LiftsT.Bd (C : ℝ)] (hbe0 : 30 * C₁ + 79 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : NameSampleSpace → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.Del n C₀ ≤ z → HasSize s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (Most ς fun p => dist (A.reduceFiltration p.1 w) ((𝒮 p).inc (u p)) ≤ e) →
    (∀ p E, Hat s E L → dist (prZ L (u p)) ((𝒮 p).T.TowerInterpolant j α E) ≤ s.ti 1) →
    ς + s.ti 1 ≤ ε → e + 4 * s.ti 1 ≤ ε → ε ≤ 1 / 2 →
    AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.TowerInterpolant j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', eqn1, hproj⟩ := AbcNumberFields.LiftsT.op_proj (n := n) hA h₀ (C₁ + 1) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hproj,
    AbcNumberFields.LiftsT.eventually_exists_isRat_isLift_clip_atScale (n := n) hA h₀ 1 (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.transport (n := n) hA h₀,
    AbcNumberFields.LiftsT.eventually_fit_of_hasSize_atScale n (C₀ := C₀) (by omega),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale,
    AbcNumberFields.LiftsT.eventually_window_atScale,
    AbcNumberFields.LiftsT.eventually_mul_pow_mul_er_le_atScale n 0 1 (AbcNumberFields.LiftsT.T_self (n : ℝ)),
    AbcNumberFields.LiftsT.ev_lam_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num))]
    with s hproj hclip htr fit ⟨_, er, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL hrat hD near hu hς he hε
  clear hbe0 eqn1
  have ti : s.ti (C₁ + 1) ≤ s.ti 1 := anti (by omega)
  have hw₀ : 0 ≤ wd (AbcNumberFields.LiftsT.eta s) := by linarith [hw.wd_ge, hw.pos]
  obtain ⟨w', hrat', -, hred⟩ := hproj 𝒮 L w _ D u hL.loc hrat (pow_le_pow_right₀ hl (by omega)) hD
  have lift : AbcNumberFields.LiftsT.IsLift 𝒮 (ς + s.ti 1) (e + 2 * s.ti 1) w' (fun p => (𝒮 p).T.TowerInterpolant j α) L :=
    (near.and hred).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).inc_dist] at h₃
      linarith [dist_triangle (A.reduceFiltration p.1 w') ((𝒮 p).inc (prZ L (u p))) ((𝒮 p).inc ((𝒮 p).T.TowerInterpolant j α E))]
  have unit : √(n * wd (AbcNumberFields.LiftsT.eta s)) ≤ 1 := by
    have h₁ : (AbcNumberFields.LiftsT.er s) 1 ≤ 1 := by simpa [AbcNumberFields.LiftsT.er] using er (Nat.zero_le 1)
    have h₂ : n * wd (AbcNumberFields.LiftsT.eta s) ≤ n * (AbcNumberFields.LiftsT.er s) 2 := by gcongr; exact hw.wd_le
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := hclip 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.mix_nrm j hj α hα E hE).1,
    (norm_interpolation_le _ hj hα hw₀ hE).trans unit, ((isNormalPoint_Ga _ hj hα).inN E hE).mean⟩) (fit z L hz hL) (by linarith)
    (by linarith [pos 1]) hrat' lift
  exact htr 𝒮 _ y L z _ _ ε _ (fun p => ⟨(isNormalPoint_Ga _ hj hα).eqv, Ga_le_FZ _ hj hα⟩) hz hL hy hlift hς (by linarith)
end AbcFoundations.JetTheory.Double
