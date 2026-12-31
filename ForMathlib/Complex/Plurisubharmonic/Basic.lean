import ForMathlib.Complex.Plurisubharmonic.Defs
import ForMathlib.Complex.Levi.Holomorphic

open Filter Topology Set Metric Real InnerProductSpace

namespace SeveralVariables

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F] {w w₁ w₂ : E → EReal}
  {φ : E → ℝ} {z : E} {U V : Set E}

theorem _root_.InnerProductSpace.HarmonicAt.exists_analyticAt_re_eq {h : ℂ → ℝ} {z : ℂ}
    (hh : HarmonicAt h z) : ∃ F : ℂ → ℂ, AnalyticAt ℂ F z ∧ (fun t ↦ (F t).re) =ᶠ[𝓝 z] h := by
  obtain ⟨r, hr, on_ball⟩ := eventually_nhds_iff_ball.1 hh.eventually
  obtain ⟨F, hF, eq⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq on_ball
  exact ⟨F, hF z (mem_ball_self hr), eq.eventuallyEq_of_mem (ball_mem_nhds z hr)⟩

theorem _root_.InnerProductSpace.HarmonicAt.add_mul_norm_sq {h : ℂ → ℝ} {z : ℂ}
    (hh : HarmonicAt h z) (c : ℝ) : ContDiffAt ℝ 2 (fun t ↦ h t + c * ‖t‖ ^ 2) z ∧
      leviFormDiag (fun t ↦ h t + c * ‖t‖ ^ 2) z 1 = c := by
  obtain ⟨F, hF, eq⟩ := hh.exists_analyticAt_re_eq
  have square : ContDiffAt ℝ 2 (fun t : ℂ ↦ c * ‖t‖ ^ 2) z :=
    contDiffAt_const.mul (contDiffAt_id.norm_sq ℂ)
  exact ⟨hh.1.add square, by simp [leviFormDiag_add hh.1 square, leviFormDiag_const_mul,
    leviFormDiag_norm_sq_id, ← leviFormDiag_congr eq, leviFormDiag_re hF]⟩

theorem laplacianGE_coe {u : ℂ → ℝ} (hu : ContDiffAt ℝ 2 u 0) :
    LaplacianGE (u ·) (leviFormDiag u 0 1) := by
  intro h hh b lt le eq
  obtain ⟨smooth, levi⟩ := hh.add_mul_norm_sq b
  have le_b : leviFormDiag u 0 1 ≤ b :=
    (leviFormDiag_le_leviFormDiag_of_eventuallyLE hu smooth
      (le.mono fun _ ↦ EReal.coe_le_coe_iff.1) (by simpa using eq) 1).trans_eq levi
  exact lt.not_ge le_b

theorem laplacianGE_const (a : EReal) : LaplacianGE (fun _ ↦ a) 0 := by
  rintro h hh b neg le rfl
  exact laplacianGE_coe contDiffAt_const h hh b (by simpa) le rfl

namespace LaplacianGE

variable {u v : ℂ → EReal} {c c' : ℝ}

theorem mono (hu : LaplacianGE u c) (le : c' ≤ c) : LaplacianGE u c' :=
  fun h hh b lt ↦ hu h hh b (lt.trans_le le)

theorem of_eventuallyLE (hu : LaplacianGE u c) (le : u ≤ᶠ[𝓝 0] v) (eq : u 0 = v 0) :
    LaplacianGE v c :=
  fun h hh b lt above ↦ eq ▸ hu h hh b lt (le.trans above)

theorem add (hu : LaplacianGE u c) {g q : ℂ → ℝ} (hg : HarmonicAt g 0) (hq : ContinuousAt q 0) :
    LaplacianGE (fun t ↦ u t + (g t + q t * ‖t‖ ^ 2 : ℝ)) (c + q 0) := by
  intro h hh b lt above eq
  obtain ⟨b', lt_b', b'_lt⟩ := exists_between (sub_lt_iff_lt_add.2 lt)
  refine hu (h - g) (hh.sub hg) b' b'_lt ?_ (by simp [← eq, EReal.add_sub_cancel_right])
  filter_upwards [above, (hq.const_sub b).eventually_lt_const lt_b'] with t le near
  refine (EReal.addLECancellable_coe _).add_le_add_iff_right.1 (le.trans (EReal.coe_le_coe ?_))
  rw [Pi.sub_apply]
  linear_combination ‖t‖ ^ 2 * near.le

theorem const_mul (hu : LaplacianGE u c) {a : ℝ} (ha : 0 ≤ a) :
    LaplacianGE (fun t ↦ a * u t) (a * c) := by
  obtain rfl | pos := ha.eq_or_lt
  · simpa using laplacianGE_const 0
  have cancel (x : EReal) : x = (a⁻¹ : ℝ) * (a * x) := by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ pos.ne', EReal.coe_one, one_mul]
  intro h hh b lt above eq
  replace above : ∀ᶠ t in 𝓝 0, u t ≤ (a⁻¹ * h t + a⁻¹ * b * ‖t‖ ^ 2 : ℝ) :=
    above.mono fun t (le : a * u t ≤ _) ↦ by
      grw [cancel (u t), le, ← EReal.coe_mul, mul_add, mul_assoc]
  exact hu (a⁻¹ • h) hh.const_smul _ ((inv_mul_lt_iff₀ pos).2 lt) above
    ((cancel _).trans (congrArg _ eq))

end LaplacianGE

theorem PlurisubharmonicAt.comp {g : E' → E} {x : E'} (h : PlurisubharmonicAt w (g x))
    (hg : AnalyticAt ℂ g x) : PlurisubharmonicAt (w ∘ g) x :=
  ⟨h.1.comp hg.continuousAt, h.2,
    fun γ hγ centre ↦ h.laplacianGE (g ∘ γ) (hg.comp_of_eq hγ centre) (congrArg g centre)⟩

theorem PlurisubharmonicAt.of_eventuallyLE (h : PlurisubharmonicAt w₁ z)
    (hw₂ : UpperSemicontinuousAt w₂ z) (hle : ∀ᶠ y in 𝓝 z, w₁ y ≤ w₂ y) (heq : w₁ z = w₂ z) :
    PlurisubharmonicAt w₂ z where
  upperSemicontinuousAt := hw₂
  ne_top := heq ▸ h.ne_top
  laplacianGE | γ, hγ, rfl => (h.laplacianGE γ hγ rfl).of_eventuallyLE (hγ.continuousAt hle) heq

theorem PlurisubharmonicAt.congr (h : PlurisubharmonicAt w₁ z) (heq : w₁ =ᶠ[𝓝 z] w₂) :
    PlurisubharmonicAt w₂ z := by
  refine h.of_eventuallyLE (fun c hc ↦ ?_) heq.le heq.eq_of_nhds
  filter_upwards [h.upperSemicontinuousAt c (heq.eq_of_nhds.trans_lt hc), heq] with y hlt hy
  exact hy.symm.trans_lt hlt

theorem PlurisubharmonicAt.const_mul (h : PlurisubharmonicAt w z) {c : ℝ} (hc : 0 ≤ c) :
    PlurisubharmonicAt (fun y ↦ c * w y) z := by
  have multiple : ContinuousAt (fun x : EReal ↦ c * x) (w z) :=
    EReal.Tendsto.const_mul tendsto_id (by simp) (by simp)
  exact ⟨multiple.comp_upperSemicontinuousAt h.1 (monotone_mul_left_of_nonneg (mod_cast hc)),
    by simp [EReal.mul_ne_top, hc, h.ne_top],
    fun γ hγ centre ↦ mul_zero c ▸ (h.laplacianGE γ hγ centre).const_mul hc⟩

theorem PlurisubharmonicOn.mono (h : PlurisubharmonicOn w U) (hV : V ⊆ U) :
    PlurisubharmonicOn w V :=
  fun z hz ↦ h z (hV hz)

end SeveralVariables
