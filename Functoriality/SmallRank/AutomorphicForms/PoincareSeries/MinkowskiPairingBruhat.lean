import Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductFormula
section
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.WhittakerL2Bounds
section meas
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X} {μ : Measure Y}
  [SFinite ν] [SFinite μ]
theorem eL2 (f : Y → ℂ) (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ = (∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp
theorem eLpNorm_two_sq₂ (f : Y → ℂ) (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
  rw [eL2 f hf, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
theorem cs {α : X → ℂ} (hα : AEStronglyMeasurable α ν) {F : X → Y → ℂ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ≥0∞} (hB : ∀ x, α x ≠ 0 → eLpNorm (F x) 2 μ ≤ B) :
    eLpNorm (fun y => ∫ x, α x * F x y ∂ν) 2 μ ≤ (∫⁻ x, ‖α x‖ₑ ∂ν) * B := by
  set A := ∫⁻ x, ‖α x‖ₑ ∂ν with hA
  have h1 : ∀ y, ‖∫ x, α x * F x y ∂ν‖ₑ ^ 2 ≤ A * ∫⁻ x, ‖α x‖ₑ * ‖F x y‖ₑ ^ 2 ∂ν := fun y => by
    have m : Measurable fun x => F x y := hF.comp measurable_prodMk_right
    have := ENNReal.lintegral_mul_norm_pow_le (μ := ν) (f := fun x => ‖α x‖ₑ)
      (g := fun x => ‖α x‖ₑ * ‖F x y‖ₑ ^ 2) hα.enorm (hα.enorm.mul (m.enorm.pow_const 2).aemeasurable)
      (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have e : ∀ a b : ℝ≥0∞, a ^ (1 / 2 : ℝ) * (a * b ^ 2) ^ (1 / 2 : ℝ) = a * b := fun a b => by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show a * (a * b ^ 2) = (a * b) ^ 2 by ring,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    simp only [e] at this
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at this
    have h2 : ‖∫ x, α x * F x y ∂ν‖ₑ ≤ ∫⁻ x, ‖α x‖ₑ * ‖F x y‖ₑ ∂ν := by
      simpa only [enorm_mul] using enorm_integral_le_lintegral_enorm (μ := ν) fun x => α x * F x y
    refine (pow_le_pow_left' (h2.trans this) 2).trans_eq ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num; rfl
  have hm : AEMeasurable (Function.uncurry fun x y => ‖α x‖ₑ * ‖F x y‖ₑ ^ 2) (ν.prod μ) :=
    (hα.enorm.comp_fst).mul (hF.enorm.pow_const 2).aemeasurable
  have h3 : ∫⁻ y, ∫⁻ x, ‖α x‖ₑ * ‖F x y‖ₑ ^ 2 ∂ν ∂μ ≤ A * B ^ 2 := by
    rw [← lintegral_lintegral_swap hm, hA, ← lintegral_mul_const'' _ hα.enorm]
    refine lintegral_mono fun x => ?_
    by_cases h : α x = 0
    · simp [h]
    · rw [lintegral_const_mul' _ _ enorm_ne_top,
        ← eLpNorm_two_sq₂ (F x) (hF.comp measurable_prodMk_left).aestronglyMeasurable]
      exact mul_le_mul_right (pow_le_pow_left' (hB x h) 2) _
  refine (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).1 ?_
  have hi : AEStronglyMeasurable (fun y => ∫ x, α x * F x y ∂ν) μ :=
    (hα.comp_fst.mul hF.aestronglyMeasurable).prod_swap.integral_prod_right'
  rw [eLpNorm_two_sq₂ _ hi]
  refine (lintegral_mono h1).trans ?_
  erw [lintegral_const_mul'' _ hm.lintegral_prod_left']
  calc _ ≤ A * (A * B ^ 2) := mul_le_mul_right h3 _
    _ = _ := by ring
theorem holder {u f : Y → ℂ} (hu : AEStronglyMeasurable u μ) (hf : AEStronglyMeasurable f μ) :
    ∫⁻ y, ‖u y‖ₑ * ‖f y‖ₑ ∂μ ≤ eLpNorm u 2 μ * eLpNorm f 2 μ := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hu.enorm hf.enorm
  rw [eL2 _ hu, eL2 _ hf]; simpa using this
theorem pair_int {α : X → ℂ} (hα : Integrable α ν) {F : X → Y → ℂ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ≥0∞} (hB' : B ≠ ⊤)
    (hB : ∀ x, α x ≠ 0 → eLpNorm (F x) 2 μ ≤ B) {u : Y → ℂ} (hu : MemLp u 2 μ) :
    Integrable (Function.uncurry fun x y => α x * (F x y * u y)) (ν.prod μ) := by
  have hm : AEStronglyMeasurable (Function.uncurry fun x y => α x * (F x y * u y)) (ν.prod μ) :=
    hα.1.comp_fst.mul (hF.aestronglyMeasurable.mul hu.aestronglyMeasurable.comp_snd)
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.enorm]
  refine lt_of_le_of_lt (lintegral_mono (g := fun x => ‖α x‖ₑ * (B * eLpNorm u 2 μ)) fun x => ?_) ?_
  · by_cases h : α x = 0
    · simp [h]
    · simp only [Function.uncurry, enorm_mul]
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      refine mul_le_mul_right ((holder ?_ hu.aestronglyMeasurable).trans (mul_le_mul_left (hB x h) _)) _
      exact (hF.comp measurable_prodMk_left).aestronglyMeasurable
  · rw [lintegral_mul_const'' _ hα.1.enorm]
    exact ENNReal.mul_lt_top hα.2 (ENNReal.mul_lt_top hB'.lt_top hu)
theorem pair {α : X → ℂ} (hα : Integrable α ν) {F : X → Y → ℂ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ≥0∞} (hB' : B ≠ ⊤)
    (hB : ∀ x, α x ≠ 0 → eLpNorm (F x) 2 μ ≤ B) {u : Y → ℂ} (hu : MemLp u 2 μ) :
    ∫ y, (∫ x, α x * F x y ∂ν) * u y ∂μ = ∫ x, α x * ∫ y, F x y * u y ∂μ ∂ν := by
  simp_rw [← integral_mul_const, ← integral_const_mul, mul_assoc]
  exact (integral_integral_swap (pair_int hα hF hB' hB hu)).symm
theorem approx {α : X → ℂ} (hα : Integrable α ν) {F : X → Y → ℂ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ≥0∞} (hB' : B ≠ ⊤)
    (hB : ∀ x, eLpNorm (F x) 2 μ ≤ B) (σ : Submodule ℂ (Y → ℂ)) (hσ : ∀ x, F x ∈ σ)
    (hI : MemLp (fun y => ∫ x, α x * F x y ∂ν) 2 μ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ φ' ∈ σ, eLpNorm ((fun y => ∫ x, α x * F x y ∂ν) - φ') 2 μ < ε := by
  let S : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {f | ∃ φ ∈ σ, f =ᵐ[μ] φ}
      zero_mem' := ⟨0, zero_mem _, Lp.coeFn_zero _ _ _⟩
      add_mem' := fun {a b} ⟨φ, h, e⟩ ⟨φ', h', e'⟩ => ⟨φ + φ', add_mem h h', (Lp.coeFn_add a b).trans (e.add e')⟩
      smul_mem' := fun c a ⟨φ, h, e⟩ => ⟨c • φ, σ.smul_mem c h, (Lp.coeFn_smul c a).trans (e.const_smul c)⟩ }
  have hmem : hI.toLp _ ∈ S.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro u hu
    have hu' : MemLp (fun y => starRingEnd ℂ (u y)) 2 μ := (Lp.memLp u).star
    have key : ∀ (f : Y → ℂ) (hf : MemLp f 2 μ), inner ℂ u (hf.toLp f) =
        ∫ y, f y * starRingEnd ℂ (u y) ∂μ := fun f hf => by
      rw [L2.inner_def]
      refine integral_congr_ae ((hf.coeFn_toLp).mono fun y hy => ?_)
      simp [hy]
    rw [key, pair hα hF hB' (fun x _ => hB x) hu']
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    have hx : MemLp (F x) 2 μ :=
      (hB x).trans_lt hB'.lt_top
    have := (Submodule.mem_orthogonal' _ _).1 hu (hx.toLp _) ⟨F x, hσ x, hx.coeFn_toLp⟩
    simp [← key _ hx, this]
  obtain ⟨f, ⟨φ, h, e⟩, hd⟩ := EMetric.mem_closure_iff.1 hmem ε hε
  refine ⟨φ, h, ?_⟩
  rw [Lp.edist_def] at hd
  rwa [eLpNorm_congr_ae (hI.coeFn_toLp.sub e)] at hd
theorem riesz_scheffe {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {f : ι → Y → ℂ} {g : Y → ℂ}
    (hf : ∀ i, Measurable (f i)) (hg : MemLp g 2 μ) (hgm : Measurable g)
    (hn : ∀ i, eLpNorm (f i) 2 μ = eLpNorm g 2 μ)
    (ht : ∀ y, Tendsto (fun i => f i y) l (𝓝 (g y))) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ i in l, eLpNorm (g - f i) 2 μ ≤ ε := by
  set N := ∫⁻ y, ‖g y‖ₑ ^ 2 ∂μ with hN
  have hNt : N ≠ ⊤ := by rw [hN, ← eLpNorm_two_sq₂ _ hg.aestronglyMeasurable]; exact ENNReal.pow_ne_top hg.ne
  have par : ∀ a b : ℂ, ‖a + b‖ₑ ^ 2 + ‖a - b‖ₑ ^ 2 = 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := fun a b => by
    have := parallelogram_law_with_nnnorm ℂ a b
    simp only [enorm, ← ENNReal.coe_pow, ← ENNReal.coe_add, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul,
      ENNReal.coe_inj]
    simp only [sq] at this ⊢
    rw [this]; ring
  have h1 : ∀ i, ∫⁻ y, ‖g y + f i y‖ₑ ^ 2 ∂μ + ∫⁻ y, ‖g y - f i y‖ₑ ^ 2 ∂μ = 4 * N := fun i => by
    rw [← lintegral_add_left (f := fun y => ‖g y + f i y‖ₑ ^ 2) ((hgm.add (hf i)).enorm.pow_const 2)]
    simp only [par]
    rw [lintegral_add_left ((hgm.enorm.pow_const 2).const_mul 2), lintegral_const_mul' _ _ (by simp),
      lintegral_const_mul' _ _ (by simp), ← eLpNorm_two_sq₂ (f i) (hf i).aestronglyMeasurable, hn,
      eLpNorm_two_sq₂ _ hg.aestronglyMeasurable, ← hN]; ring
  rcases l.eq_or_neBot with rfl | hl
  · simp
  have h2 : 4 * N ≤ liminf (fun i => ∫⁻ y, ‖g y + f i y‖ₑ ^ 2 ∂μ) l := by
    refine le_trans (le_of_eq ?_) (lintegral_liminf_le fun i => (hgm.add (hf i)).enorm.pow_const 2)
    rw [hN, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun y => ?_
    have : Tendsto (fun i => ‖g y + f i y‖ₑ ^ 2) l (𝓝 (‖g y + g y‖ₑ ^ 2)) :=
      ENNReal.Tendsto.pow ((ht y).const_add _).enorm
    rw [this.liminf_eq, ← two_mul, enorm_mul, mul_pow]
    congr 1; simp [enorm]; norm_num
  have h4 : 4 * N ≠ ⊤ := ENNReal.mul_ne_top (by simp) hNt
  by_cases h0 : 4 * N = 0
  · refine Eventually.of_forall fun i => ?_
    have := h1 i
    rw [h0, add_eq_zero] at this
    rw [eL2 _ (hg.aestronglyMeasurable.sub (hf i).aestronglyMeasurable)]; simp [this.2]
  have h3 : 4 * N - ε ^ 2 < liminf (fun i => ∫⁻ y, ‖g y + f i y‖ₑ ^ 2 ∂μ) l :=
    (ENNReal.sub_lt_self h4 h0 (pow_ne_zero 2 hε.ne')).trans_le h2
  filter_upwards [eventually_lt_of_lt_liminf h3] with i hi
  refine (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).1 ?_
  rw [eLpNorm_two_sq₂ _ (hg.aestronglyMeasurable.sub (hf i).aestronglyMeasurable)]
  have ha : ∫⁻ y, ‖g y + f i y‖ₑ ^ 2 ∂μ ≠ ⊤ := ne_top_of_le_ne_top h4 (h1 i ▸ le_self_add)
  refine (ENNReal.add_le_add_iff_left ha).1 ?_
  simp only [Pi.sub_apply]
  rw [h1 i]
  exact tsub_le_iff_right.1 hi.le
end meas
end SymplecticTransfer.WhittakerL2Bounds
end
end
section
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.WhittakerL2Bounds
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
section fd
variable {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {D : Set H}
theorem isFundamentalDomain_preimage_mul_right (hD : IsFundamentalDomain Γ D μ) (y : H) : IsFundamentalDomain Γ ((· * y) ⁻¹' D) μ :=
  hD.preimage_of_equiv (measurePreserving_mul_right μ y).quasiMeasurePreserving
    Function.bijective_id fun g x => mul_assoc g.1 x y
theorem setLIntegral_fundamentalDomain_mul_right (hD : IsFundamentalDomain Γ D μ) {f : H → ℝ≥0∞} (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (y : H) : ∫⁻ x in D, f (x * y) ∂μ = ∫⁻ x in D, f x ∂μ := by
  rw [hD.setLIntegral_eq (isFundamentalDomain_preimage_mul_right hD y) (fun x => f (x * y))
    fun g x => by show f (g.1 * x * y) = _; rw [mul_assoc, hf _ g.2]]
  exact (measurePreserving_mul_right μ y).setLIntegral_comp_preimage_emb
    (measurableEmbedding_mulRight y) f D
theorem setIntegral_fundamentalDomain_mul_right (hD : IsFundamentalDomain Γ D μ) {f : H → ℂ} (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (y : H) : ∫ x in D, f (x * y) ∂μ = ∫ x in D, f x ∂μ := by
  rw [hD.setIntegral_eq (isFundamentalDomain_preimage_mul_right hD y) (f := fun x => f (x * y))
    fun g x => by show f (g.1 * x * y) = _; rw [mul_assoc, hf _ g.2]]
  exact (measurePreserving_mul_right μ y).setIntegral_preimage_emb
    (measurableEmbedding_mulRight y) f D
theorem eLpNorm_mul_right_restrict (hD : IsFundamentalDomain Γ D μ) {f : H → ℂ} (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (y : H) : eLpNorm (fun x => f (x * y)) 2 (μ.restrict D) = eLpNorm f 2 (μ.restrict D) := by
  have hm : AEStronglyMeasurable (fun x => f (x * y)) (μ.restrict D) ↔ AEStronglyMeasurable f (μ.restrict D) :=
    (hD.aestronglyMeasurable_on_iff (isFundamentalDomain_preimage_mul_right hD y) (f := fun x => f (x * y))
      fun g x => by show f (g.1 * x * y) = _; rw [mul_assoc, hf _ g.2]).trans
      (((measurePreserving_mul_right μ y).restrict_preimage_emb (measurableEmbedding_mulRight y)
        D).aestronglyMeasurable_comp_iff (measurableEmbedding_mulRight y) (g := f))
  by_cases h0 : AEStronglyMeasurable f (μ.restrict D)
  · rw [eL2 _ (hm.2 h0), eL2 _ h0, setLIntegral_fundamentalDomain_mul_right hD (f := fun x => ‖f x‖ₑ ^ 2) fun γ h g => by rw [hf γ h]]
  · rw [eLpNorm_of_not_aestronglyMeasurable h0, eLpNorm_of_not_aestronglyMeasurable (mt hm.1 h0)]
theorem lint_count (hD : IsFundamentalDomain Γ D μ) {S : Set H} (hS : MeasurableSet S) {N : ℝ}
    (h : ∀ x, {γ : Γ | γ.1 * x ∈ S}.Finite ∧ ({γ : Γ | γ.1 * x ∈ S}.ncard : ℝ) ≤ N)
    {f : H → ℝ≥0∞} (hm : Measurable f) (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) :
    ∫⁻ x in S, f x ∂μ ≤ ENNReal.ofReal N * ∫⁻ x in D, f x ∂μ := by
  rw [← lintegral_indicator hS, hD.lintegral_eq_tsum'', ← lintegral_tsum, ← lintegral_const_mul' _ _ (by simp)]
  · refine lintegral_mono fun x => ?_
    have e : ∀ γ : Γ, S.indicator f (γ • x) = {γ : Γ | γ.1 * x ∈ S}.indicator (fun _ => f x) γ := fun γ => by
      by_cases hx : γ.1 * x ∈ S
      · rw [Set.indicator_of_mem (by exact hx), Set.indicator_of_mem (by exact hx)]; exact hf _ γ.2 x
      · rw [Set.indicator_of_notMem (by exact hx), Set.indicator_of_notMem (by exact hx)]
    simp only [e]
    rw [← tsum_subtype, ENNReal.tsum_set_const]
    refine mul_le_mul_left ?_ _
    rw [← (h x).1.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (h x).2
  · exact fun γ => ((hm.indicator hS).comp (measurable_const_mul γ.1)).aemeasurable
theorem zero_of_norm (hD : IsFundamentalDomain Γ D μ) {f : H → ℂ} (hc : Continuous f)
    (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (h : ∫⁻ x in D, ‖f x‖ₑ ^ 2 ∂μ = 0) : f = 0 := by
  have hm : Measurable fun x => ‖f x‖ₑ ^ 2 := hc.measurable.enorm.pow_const 2
  have : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = 0 := by
    rw [hD.lintegral_eq_tsum'']
    refine ENNReal.tsum_eq_zero.2 fun γ => Eq.trans (lintegral_congr fun x => ?_) h
    show ‖f (γ.1 * x)‖ₑ ^ 2 = _
    rw [hf _ γ.2]
  rw [lintegral_eq_zero_iff hm] at this
  refine (Continuous.ae_eq_iff_eq μ hc continuous_const).1 (this.mono fun x hx => ?_)
  have : f x = 0 := by simpa using hx
  exact this
theorem eventually_eLpNorm_sub_mul_right_le (hD : IsFundamentalDomain Γ D μ) {f : H → ℂ} (hc : Continuous f)
    (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (h2 : MemLp f 2 (μ.restrict D)) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (1 : H), eLpNorm (f - fun x => f (x * y)) 2 (μ.restrict D) ≤ ε :=
  riesz_scheffe (fun y => (hc.comp (continuous_mul_const y)).measurable) h2 hc.measurable (eLpNorm_mul_right_restrict hD hf)
    (fun x => by simpa [Function.comp_def] using (hc.comp (continuous_const_mul x)).tendsto 1) ε hε
end fd
section conv
variable {X : Type} [MeasurableSpace X]
def conv (ν : Measure X) (j : X → H) (α : X → ℂ) (φ : H → ℂ) (g : H) : ℂ := ∫ x, α x * φ (g * j x) ∂ν
def LocallyBoundedOnSupport (j : X → H) (α : X → ℂ) (φ : H → ℂ) : Prop :=
  ∀ K, IsCompact K → ∃ C, ∀ g ∈ K, ∀ x, α x ≠ 0 → ‖φ (g * j x)‖ ≤ C
theorem LocallyBoundedOnSupport.of_bdd {j : X → H} {α : X → ℂ} {φ : H → ℂ} (h : ∃ C, ∀ g, ‖φ g‖ ≤ C) : LocallyBoundedOnSupport j α φ :=
  fun _ _ => h.imp fun _ h _ _ _ _ => h _
theorem LocallyBoundedOnSupport.of_cpt {α : H → ℂ} {φ : H → ℂ} (h : HasCompactSupport α) (hc : Continuous φ) :
    LocallyBoundedOnSupport id α φ := fun K hK => by
  obtain ⟨C, hC⟩ := (hK.mul h).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun g hg x hx => hC _ (Set.mul_mem_mul hg (subset_tsupport _ hx))⟩
variable {ν : Measure X} [SFinite ν] {j : X → H} {α : X → ℂ} {φ : H → ℂ}
theorem LocallyBoundedOnSupport.le {C : ℝ} {a z : ℂ} (h : a ≠ 0 → ‖z‖ ≤ C) : ‖a * z‖ ≤ ‖a‖ * C := by
  by_cases e : a = 0
  · simp [e]
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h e) (norm_nonneg _)
theorem measurable_uncurry_mul_right (hj : Measurable j) (hc : Continuous φ) :
    Measurable (Function.uncurry fun x g => φ (g * j x)) :=
  hc.measurable.comp (measurable_snd.mul (hj.comp measurable_fst))
theorem conv_int (hj : Measurable j) (hα : Integrable α ν) (hc : Continuous φ) (h : LocallyBoundedOnSupport j α φ) (g : H) :
    Integrable (fun x => α x * φ (g * j x)) ν := by
  obtain ⟨C, hC⟩ := h {g} isCompact_singleton
  exact (hα.norm.mul_const C).mono'
    (hα.1.mul (hc.measurable.comp (hj.const_mul g)).aestronglyMeasurable)
    (Eventually.of_forall fun x => LocallyBoundedOnSupport.le (hC g rfl x))
theorem conv_cont (hj : Measurable j) (hα : Integrable α ν) (hc : Continuous φ) (h : LocallyBoundedOnSupport j α φ) :
    Continuous (conv ν j α φ) := continuous_iff_continuousAt.2 fun g₀ => by
  obtain ⟨K, hK, hg⟩ := exists_compact_mem_nhds g₀
  obtain ⟨C, hC⟩ := h K hK
  refine continuousAt_of_dominated (bound := fun x => ‖α x‖ * C) (Eventually.of_forall fun g =>
    (conv_int hj hα hc h g).1) ?_ (hα.norm.mul_const C) (Eventually.of_forall fun x => ?_)
  · filter_upwards [hg] with g hg using Eventually.of_forall fun x => LocallyBoundedOnSupport.le (hC g hg x)
  · exact (continuous_const.mul (hc.comp (continuous_mul_const _))).continuousAt
theorem conv_bdd (hα : Integrable α ν) (h : ∃ C, ∀ g, ‖φ g‖ ≤ C) : ∃ C, ∀ g, ‖conv ν j α φ g‖ ≤ C := by
  obtain ⟨C, hC⟩ := h
  exact ⟨_, fun g => norm_integral_le_of_norm_le (hα.norm.mul_const C)
    (Eventually.of_forall fun x => LocallyBoundedOnSupport.le fun _ => hC _)⟩
theorem conv_inv {γ : H} (hf : ∀ g, φ (γ * g) = φ g) (g : H) : conv ν j α φ (γ * g) = conv ν j α φ g := by
  simp only [conv, mul_assoc, hf]
theorem fubini_integral_conv_mul_swap (hj : Measurable j) (hα : Integrable α ν) (hc : Continuous φ) (h : LocallyBoundedOnSupport j α φ)
    {U : Subgroup H} {ρ : Measure U} {E K : Set U} (hE : ρ E = 1) (hK : IsCompact K) (hEK : E ⊆ K)
    (hEm : NullMeasurableSet E ρ) {c : U → ℂ} (cm : Measurable c) (c1 : ∀ u, ‖c u‖ ≤ 1) (g : H) :
    ∫ u in E, conv ν j α φ (u.1 * g) * c u ∂ρ = ∫ x, α x * ∫ u in E, φ (u.1 * (g * j x)) * c u ∂ρ ∂ν := by
  have : IsFiniteMeasure (ρ.restrict E) := ⟨by simp [hE]⟩
  obtain ⟨C, hC⟩ := h _ (hK.image (continuous_subtype_val.mul (continuous_const (y := g))))
  have hm : Measurable (Function.uncurry fun x (u : U) => φ (u.1 * (g * j x))) :=
    hc.measurable.comp ((measurable_subtype_coe.comp measurable_snd).mul
      ((hj.comp measurable_fst).const_mul g))
  have := pair (ν := ν) (μ := ρ.restrict E) hα hm (B := ENNReal.ofReal C) (by simp) (u := c) ?_
    (MemLp.of_bound cm.aestronglyMeasurable 1 (Eventually.of_forall c1))
  · simpa only [conv, mul_assoc] using this
  · intro x hx
    refine (eLpNorm_le_of_ae_bound (f := fun u : U => φ (u.1 * (g * j x))) (C := C)
      (hm.comp measurable_prodMk_left).aestronglyMeasurable ?_).trans (by simp [hE])
    filter_upwards [ae_restrict_mem₀ hEm] with u hu
    rw [← mul_assoc]; exact hC _ ⟨u, hEK hu, rfl⟩ x hx
theorem conv_cusp (hj : Measurable j) (hα : Integrable α ν) (hc : Continuous φ) (h : LocallyBoundedOnSupport j α φ)
    {Γ : Subgroup H} {𝒩 : Set (Subgroup H)} (hφ : Cuspidal Γ 𝒩 φ) : Cuspidal Γ 𝒩 (conv ν j α φ) := by
  intro U hU ρ E q g
  obtain ⟨K, hK, hEK⟩ := q.2.2.2
  have := fubini_integral_conv_mul_swap hj hα hc h q.2.2.1 hK hEK q.2.1.nullMeasurableSet (c := fun _ => 1)
    measurable_const (by simp) g
  simpa [hφ U hU ρ E q] using this
variable {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {D : Set H} {𝒩 : Set (Subgroup H)}
theorem conv_C2 (hD : IsFundamentalDomain Γ D μ) (hj : Measurable j) (hα : Integrable α ν)
    (h : LocallyBoundedOnSupport j α φ) (hφ : φ ∈ C2 Γ 𝒩 μ D) : conv ν j α φ ∈ C2 Γ 𝒩 μ D :=
  ⟨conv_cont hj hα hφ.1 h, fun γ hγ => conv_inv (hφ.2.1 γ hγ),
    (cs hα.1 (measurable_uncurry_mul_right hj hφ.1)
      fun x _ => (eLpNorm_mul_right_restrict hD hφ.2.1 (j x)).le).trans_lt (ENNReal.mul_lt_top hα.2 hφ.2.2.1),
    conv_cusp hj hα hφ.1 h hφ.2.2.2⟩
theorem conv_mem (hD : IsFundamentalDomain Γ D μ) (hj : Measurable j) (hα : Integrable α ν)
    (h : LocallyBoundedOnSupport j α φ) {σ : Submodule ℂ (H → ℂ)} (hσ : ClosedInv Γ 𝒩 μ D σ) (hφ : φ ∈ σ) :
    conv ν j α φ ∈ σ :=
  have c := hσ.1 hφ
  hσ.2.2 _ (conv_C2 hD hj hα h c) (approx hα (measurable_uncurry_mul_right hj c.1) c.2.2.1.ne
    (fun x => (eLpNorm_mul_right_restrict hD c.2.1 (j x)).le) σ (fun x => hσ.2.1 (j x) φ hφ) (conv_C2 hD hj hα h c).2.2.1)
end conv
theorem bruhat (hB : InBruhat) (μ : Measure H) [μ.IsHaarMeasure] {N : Subgroup H}
    (hN : IsClosed (N : Set H)) (ν : Measure N) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {f : H → ℂ} (hc : Continuous f) (hf : Integrable f μ) (h0 : ∀ x, ∫ a, f (a.1 * x) ∂ν = 0) :
    ∫ x, f x ∂μ = 0 := by
  have := locallyCompactSpace_closed_subgroup hN
  have := haar_inv_of_right ν
  obtain ⟨β, βc, hβ⟩ := hB H N hN ν inferInstance inferInstance
  have bm : Measurable fun p : H × N => β (p.2.1 * p.1) :=
    βc.measurable.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)
  have b1 : ∀ x, ∫ a : N, ((β (a.1 * x) : ℝ) : ℂ) ∂ν = 1 := fun x => by
    rw [integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae (f := fun a : N => (β (a.1 * x) : ℝ))
      (Eventually.of_forall fun a => NNReal.coe_nonneg _)
      (bm.comp measurable_prodMk_left).coe_nnreal_real.aestronglyMeasurable]
    simp [hβ]
  have hm : Measurable (Function.uncurry fun x (a : N) => f x * ((β (a.1 * x) : ℝ) : ℂ)) :=
    (hc.measurable.comp measurable_fst).mul (Complex.measurable_ofReal.comp bm.coe_nnreal_real)
  have i1 : Integrable (Function.uncurry fun x (a : N) => f x * ((β (a.1 * x) : ℝ) : ℂ)) (μ.prod ν) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.enorm.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) hf.2
    simp only [Function.uncurry, enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    simp [enorm, hβ]
  have hm2 : Measurable (Function.uncurry fun x (a : N) => f (a.1⁻¹ * x) * ((β x : ℝ) : ℂ)) :=
    (hc.measurable.comp ((measurable_subtype_coe.comp measurable_snd).inv.mul measurable_fst)).mul
      (Complex.measurable_ofReal.comp (βc.measurable.comp measurable_fst).coe_nnreal_real)
  have i2 : Integrable (Function.uncurry fun x (a : N) => f (a.1⁻¹ * x) * ((β x : ℝ) : ℂ)) (μ.prod ν) := by
    refine ⟨hm2.aestronglyMeasurable, ?_⟩
    have := i1.2
    rw [HasFiniteIntegral, lintegral_prod_symm _ hm.enorm.aemeasurable] at this
    rw [HasFiniteIntegral, lintegral_prod_symm _ hm2.enorm.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun a => ?_) this
    rw [← lintegral_mul_left_eq_self _ a.1]
    simp [Function.uncurry]
  calc ∫ x, f x ∂μ = ∫ x, ∫ a : N, f x * ((β (a.1 * x) : ℝ) : ℂ) ∂ν ∂μ := by
        simp only [integral_const_mul, b1, mul_one]
    _ = ∫ a : N, ∫ x, f (a.1⁻¹ * x) * ((β x : ℝ) : ℂ) ∂μ ∂ν := by
        rw [integral_integral_swap i1]
        refine integral_congr_ae (Eventually.of_forall fun a => ?_)
        show _ = ∫ x, f (a.1⁻¹ * x) * ((β x : ℝ) : ℂ) ∂μ
        rw [← integral_mul_left_eq_self (fun x => f (a.1⁻¹ * x) * ((β x : ℝ) : ℂ)) a.1]
        simp
    _ = 0 := by
        rw [← integral_integral_swap i2]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
        show ∫ a : N, f (a.1⁻¹ * x) * ((β x : ℝ) : ℂ) ∂ν = 0
        rw [integral_mul_const, ← integral_inv_eq_self]
        simp [h0]
end SymplecticTransfer.WhittakerL2Bounds
end
end
section
open NumberField MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.WhittakerL2Bounds
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) {φ φ' : GA F S0 n → ℂ}
theorem E_fin : IsFiniteMeasure (m.ν.restrict m.E) := ⟨by simp [m.q.2.2.1]⟩
theorem W_int (hc : Continuous φ) (g : GA F S0 n) :
    Integrable (fun u : adelicUnipotentRadicalSp S0 (wtB n) => φ (u.1 * g) * ψ.N u.1) (m.ν.restrict m.E) := by
  obtain ⟨K, hK, hE⟩ := m.q.2.2.2
  have := m.q.1
  exact (ContinuousOn.integrableOn_compact hK ((hc.comp (continuous_subtype_val.mul
    continuous_const)).mul (ψ.N_cont.comp continuous_subtype_val)).continuousOn).mono_set hE
theorem W_add (hc : Continuous φ) (hc' : Continuous φ') (g : GA F S0 n) :
    Wφ ψ m (φ + φ') g = Wφ ψ m φ g + Wφ ψ m φ' g := by
  simp only [Wφ, Pi.add_apply, add_mul]
  exact integral_add (W_int ψ m hc g) (W_int ψ m hc' g)
theorem W_smul (c : ℂ) (g : GA F S0 n) : Wφ ψ m (c • φ) g = c * Wφ ψ m φ g := by
  simp only [Wφ, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
theorem W_le {g : GA F S0 n} {C : ℝ} (h : ∀ u ∈ m.E, ‖φ (u.1 * g)‖ ≤ C) : ‖Wφ ψ m φ g‖ ≤ C := by
  have := E_fin m
  refine (norm_integral_le_of_norm_le_const (C := C) ?_).trans (by simp [Measure.real, m.q.2.2.1])
  filter_upwards [ae_restrict_mem₀ m.q.2.1.nullMeasurableSet] with u hu
  rw [norm_mul, ψ.N_norm, mul_one]; exact h u hu
theorem W_left (hM : InMeas m) (hf : ∀ γ ∈ ΓG S0 n, ∀ g, φ (γ * g) = φ g) {a : GA F S0 n}
    (ha : a ∈ adelicUnipotentRadicalSp S0 (wtB n)) (g : GA F S0 n) : Wφ ψ m φ (a * g) = (ψ.N a)⁻¹ * Wφ ψ m φ g := by
  have := m.q.1
  have := hM.2.1 _ m.ν m.q.1
  have := setIntegral_fundamentalDomain_mul_right m.q.2.1 (f := fun u : adelicUnipotentRadicalSp S0 (wtB n) => φ (u.1 * g) * ψ.N u.1) (fun γ h u => by
    have h' : γ.1 ∈ ΓG S0 n := h
    simp only [Subgroup.coe_mul, mul_assoc, hf _ h', ψ.N_mul γ.2 u.2, ψ.N_Γ h', one_mul]) ⟨a, ha⟩
  rw [Wφ, Wφ, ← this, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Subgroup.coe_mul, mul_assoc, ψ.N_mul u.2 ha]
  field_simp [ψ.N_ne a]
end SymplecticTransfer.WhittakerL2Bounds
end
end
section
open NumberField MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.WhittakerL2Bounds
open AdelicSymplecticBasics
section abs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem co_cont (σ : URep G) (u u' : σ.E) : Continuous (σ.co u u') := continuous_const.inner (σ.cont u)
theorem co_le (σ : URep G) (u u' : σ.E) (g : G) : ‖σ.co u u' g‖ ≤ ‖u'‖ * ‖u‖ := by
  simpa [URep.co] using norm_inner_le_norm (𝕜 := ℂ) u' (σ.ρ g u)
theorem rho_mul (σ : URep G) (g h : G) (x : σ.E) : σ.ρ (g * h) x = σ.ρ g (σ.ρ h x) := by rw [map_mul]; rfl
theorem sFinite_haarAny : SFinite (haarAny G) := inferInstance
theorem inner_inv (σ : URep G) (g : G) (a b : σ.E) : inner ℂ (σ.ρ g⁻¹ a) b = inner ℂ a (σ.ρ g b) := by
  rw [← (σ.ρ g).inner_map_map, ← rho_mul]; simp
theorem co_inv (σ : URep G) (u u' : σ.E) (g : G) : σ.co u u' g⁻¹ = starRingEnd ℂ (σ.co u' u g) := by
  rw [URep.co, URep.co, ← inner_conj_symm, inner_inv]
theorem co_L2 (σ : URep G) (u u' : σ.E) {μ : Measure G} (h : Integrable (σ.co u u') μ) :
    MemLp (σ.co u u') 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm h.1]
  refine (h.norm.const_mul (‖u'‖ * ‖u‖)).mono' ((co_cont σ u u').norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (co_le σ u u' g) (norm_nonneg _)
theorem int_conj {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} (h : Integrable f μ) :
    Integrable (fun x => starRingEnd ℂ (f x)) μ := Complex.conjCLE.toContinuousLinearMap.integrable_comp h
theorem int_shift {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {ν : Measure G}
    [ν.IsHaarMeasure] {a : X → ℂ} (ha : Integrable a μ) {M : G → ℂ} (Mc : Continuous M)
    (Mi : Integrable M ν) {s : X → G} (hs : Measurable s) {b : G → ℂ} (bc : Continuous b) {C : ℝ}
    (hC : ∀ y, ‖b y‖ ≤ C) :
    Integrable (Function.uncurry fun x y => a x * (M (s x * y) * b y)) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (Function.uncurry fun x y => a x * (M (s x * y) * b y)) (μ.prod ν) :=
    ha.1.comp_fst.mul ((Mc.measurable.comp ((hs.comp measurable_fst).mul measurable_snd)).mul
      (bc.measurable.comp measurable_snd)).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.enorm]
  refine lt_of_le_of_lt (lintegral_mono (g := fun x => ‖a x‖ₑ * ((∫⁻ y, ‖M y‖ₑ ∂ν) * ENNReal.ofReal C))
    fun x => ?_) ?_
  · simp only [Function.uncurry, enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top, ← lintegral_mul_left_eq_self (fun y => ‖M y‖ₑ) (s x),
      ← lintegral_mul_const' _ _ (by simp)]
    refine mul_le_mul_right (lintegral_mono fun y => mul_le_mul_right ?_ _) _
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC y)
  · rw [lintegral_mul_const'' _ ha.1.enorm]
    exact ENNReal.mul_lt_top ha.2 (ENNReal.mul_lt_top Mi.2 (by simp))
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [LocallyCompactSpace R]
  [T2Space R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
theorem integral_pairing_mul_right_swap (hD : IsFundamentalDomain Γ D μ) {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {a : X → ℂ} (ha : Integrable a ν) {j : X → H} (hj : Measurable j) {φ φ' : H → ℂ} (hc : Continuous φ)
    (hf : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) (h2 : MemLp φ 2 (μ.restrict D)) (h2' : MemLp φ' 2 (μ.restrict D)) :
    ∫ y in D, (∫ x, a x * φ (y * j x) ∂ν) * starRingEnd ℂ (φ' y) ∂μ =
      ∫ x, a x * ∫ y in D, φ (y * j x) * starRingEnd ℂ (φ' y) ∂μ ∂ν :=
  pair ha (measurable_uncurry_mul_right hj hc) h2.ne (fun x _ => (eLpNorm_mul_right_restrict hD hf (j x)).le) h2'.star
theorem contains_abs (hO : InSchurOrth) (hD : IsFundamentalDomain Γ D μ) (hfin : μ D < ⊤)
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] (ν : Measure R) [ν.IsHaarMeasure]
    (i : R →* H) (ic : Continuous i) (j : G →* R) (jc : Continuous j) (π : R →* G) (hπ : ∀ z, π (j z) = z)
    (σ : URep G) (u u' : σ.E) (hi : Integrable (σ.co u' u') μG) {M M' : R → ℂ} (Mc : Continuous M)
    (Mi : Integrable M ν) (hM : ∀ y, M y = starRingEnd ℂ (σ.co u u' (π y)) * M' y)
    (hM' : ∀ z y, M' (j z * y) = M' y) {φ : H → ℂ} (hc : Continuous φ)
    (hf : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) (hb : ∃ C, ∀ g, ‖φ g‖ ≤ C) (h0 : conv ν i M φ ≠ 0) :
    ∃ u₀ : σ.E, u₀ ≠ 0 ∧ ∀ g, ∫ x in D, conv ν i M φ (x * i (j g)) * starRingEnd ℂ (conv ν i M φ x) ∂μ =
      σ.co u₀ u₀ g := by
  have := haar_inv_of_right μG
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hfin⟩
  have u0 : u' ≠ 0 := by
    rintro rfl
    exact h0 (funext fun g => by simp [conv, hM, URep.co])
  obtain ⟨d, dp, hd⟩ := (hO G μG inferInstance inferInstance σ).1 ⟨u', u0, co_L2 σ _ _ hi⟩
  have mi := int_conj hi
  have pc := conv_cont (ν := ν) ic.measurable Mi hc (LocallyBoundedOnSupport.of_bdd hb)
  have pi : ∀ γ ∈ Γ, ∀ g, conv ν i M φ (γ * g) = conv ν i M φ g := fun γ h => conv_inv (hf γ h)
  obtain ⟨C', hC'⟩ := conv_bdd (j := i) Mi hb
  obtain ⟨C, hC⟩ := hb
  have b : ∀ g h, ∫ x, starRingEnd ℂ (σ.co u' u' x) * conv ν i M φ (h * i (j (x * g))) ∂μG =
      (d : ℂ)⁻¹ * σ.co u' u' g * conv ν i M φ h := fun g h => by
    have e : ∀ z, conv ν i M φ (h * i (j z)) = ∫ y, M ((j z)⁻¹ * y) * φ (h * i y) ∂ν := fun z => by
      rw [← integral_mul_left_eq_self _ (j z)]; simp [conv, mul_assoc]
    simp only [e, ← integral_const_mul]
    rw [integral_integral_swap (int_shift mi Mc Mi (s := fun x => (j (x * g))⁻¹) (by fun_prop)
      (b := fun y => φ (h * i y)) (by fun_prop) fun y => hC _), conv, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have e2 : ∀ x, starRingEnd ℂ (σ.co u' u' x) * (M ((j (x * g))⁻¹ * y) * φ (h * i y)) =
        (σ.co (σ.ρ g u') (σ.ρ (π y) u) x * starRingEnd ℂ (σ.co u' u' x)) * (M' y * φ (h * i y)) := fun x => by
      rw [hM, ← map_inv, hM', map_mul, hπ]
      simp only [URep.co, inner_conj_symm, rho_mul, inner_inv]
      ring
    simp only [e2]
    rw [integral_mul_const, (hd _ _ _ _).2, hM]
    simp only [URep.co, inner_conj_symm]
    ring
  set φ' := conv ν i M φ with hφ'
  have p2 : MemLp φ' 2 (μ.restrict D) := MemLp.of_bound pc.aestronglyMeasurable C' (Eventually.of_forall hC')
  set c : G → ℂ := fun g => ∫ x in D, φ' (x * i (j g)) * starRingEnd ℂ (φ' x) ∂μ with hcd
  have c1 : ∀ g, ∫ x, starRingEnd ℂ (σ.co u' u' x) * c (x * g) ∂μG = (d : ℂ)⁻¹ * σ.co u' u' g * c 1 := fun g => by
    rw [← integral_pairing_mul_right_swap hD mi (j := fun x => i (j (x * g))) (by fun_prop) pc pi p2 p2]
    simp only [b, hcd, mul_assoc, integral_const_mul, map_one, mul_one]
  have c2 : ∀ g, ∫ x, starRingEnd ℂ (σ.co u' u' x) * c (g * x) ∂μG = (d : ℂ)⁻¹ * σ.co u' u' 1 * c g := fun g => by
    rw [← integral_pairing_mul_right_swap hD mi (j := fun x => i (j (g * x))) (by fun_prop) pc pi p2 p2]
    have := fun y => b 1 (y * i (j g))
    simp only [mul_one, mul_assoc] at this
    simp only [this, hcd, mul_assoc, integral_const_mul, map_mul]
  have c3 : ∀ z, c z⁻¹ = starRingEnd ℂ (c z) := fun z => by
    simp only [hcd]
    rw [← integral_conj, ← setIntegral_fundamentalDomain_mul_right hD (f := fun x => φ' (x * i (j z⁻¹)) * starRingEnd ℂ (φ' x))
      (fun γ h g => by simp only [mul_assoc, pi γ h]) (i (j z))]
    simp [mul_assoc, mul_comm]
  have n1 : σ.co u' u' 1 = ((‖u'‖ ^ 2 : ℝ) : ℂ) := by simp [URep.co, inner_self_eq_norm_sq_to_K]
  have c4 : ∀ g, σ.co u' u' g * c 1 = ((‖u'‖ ^ 2 : ℝ) : ℂ) * c g := fun g => by
    have := c1 g
    rw [← integral_inv_eq_self] at this
    have e : ∀ x, starRingEnd ℂ (σ.co u' u' x⁻¹) * c (x⁻¹ * g) =
        starRingEnd ℂ (starRingEnd ℂ (σ.co u' u' x) * c (g⁻¹ * x)) := fun x => by
      rw [map_mul, ← c3, co_inv]; simp
    simp only [e] at this
    rw [integral_conj, c2, c3, n1] at this
    have d0 : (d : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast dp.ne')
    apply mul_left_cancel₀ d0
    rw [← mul_assoc, ← this]; simp [mul_assoc]
  have r1 : c 1 = ((∫ x in D, ‖φ' x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    simp only [hcd, map_one, mul_one, Complex.mul_conj']
    rw [← integral_complex_ofReal]; simp
  set r := ∫ x in D, ‖φ' x‖ ^ 2 ∂μ with hr
  have r0 : 0 ≤ r := integral_nonneg fun _ => sq_nonneg _
  have rp : r ≠ 0 := fun h => h0 (zero_of_norm hD pc pi (by
    rw [hr, integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm p2.aestronglyMeasurable).1 p2)] at h
    refine (lintegral_eq_zero_iff (pc.measurable.enorm.pow_const 2)).2 (h.mono fun x hx => ?_)
    simpa using hx))
  have nu : ‖u'‖ ≠ 0 := norm_ne_zero_iff.2 u0
  refine ⟨((√r / ‖u'‖ : ℝ) : ℂ) • u', smul_ne_zero (by
    exact_mod_cast div_ne_zero (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne r0 rp.symm)) nu) u0, fun g => ?_⟩
  show c g = _
  have nu' : ((‖u'‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 nu
  apply mul_left_cancel₀ nu'
  rw [← c4, r1]
  simp only [URep.co, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have : ((r : ℝ) : ℂ) = ((‖u'‖ ^ 2 * (√r / ‖u'‖) * (√r / ‖u'‖) : ℝ) : ℂ) := by
    congr 1; field_simp; rw [Real.sq_sqrt r0]
  rw [this]; push_cast; ring
end abs
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
end SymplecticTransfer.WhittakerL2Bounds
end
end
section
open NumberField MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.WhittakerL2Bounds
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem bump_re {V : Set (Sp n ℝ)} (hV : V ∈ 𝓝 1) : ∃ a : Sp n ℝ → ℝ, SmoothC (fun g => (a g : ℂ)) ∧
    Continuous a ∧ HasCompactSupport a ∧ (∀ x, 0 ≤ a x) ∧ a 1 = 1 ∧ ∀ x, a x ≠ 0 → x ∈ V := by
  obtain ⟨U, hU, hUV⟩ := (mem_nhds_induced _ _ _).1 hV
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (E := Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) (x := fun i j => (1 : Sp n ℝ).val i j) (s := U) hU
  have cs : HasCompactSupport fun g : Sp n ℝ => f fun i j => g.val i j :=
    HasCompactSupport.comp_isClosedEmbedding h2 isClosedEmbedding_symplectic_val
  refine ⟨fun g => f fun i j => g.val i j, ⟨cs.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp),
    fun x => (f x : ℂ), Complex.ofRealCLM.contDiff.comp h3, fun _ => rfl⟩,
    h3.continuous.comp continuous_subtype_val, cs, fun x => (h4 ⟨_, rfl⟩).1, h5,
    fun x hx => hUV (h1 (subset_tsupport _ hx))⟩
theorem bump_A {V : Set (GA F S0 n)} (hV : V ∈ 𝓝 1) : ∃ a : GA F S0 n → ℝ, IsAdelicTestFunction (fun g => (a g : ℂ)) ∧
    Continuous a ∧ HasCompactSupport a ∧ (∀ x, 0 ≤ a x) ∧ a 1 ≠ 0 ∧ (∀ x, a x ≠ 0 → x ∈ V) ∧
    ∀ᶠ h in 𝓝 (1 : FiniteAdelicSymplecticGroup F S0 n), ∀ x, a ((1, h) * x) = a x := by
  obtain ⟨V1, h1, Vf, hf, e1⟩ := mem_nhds_prod_iff.1 (show V ∈ 𝓝 ((1, 1) : GA F S0 n) from hV)
  obtain ⟨Vr, hr, Vs, hs, e2⟩ := mem_nhds_prod_iff.1 (show V1 ∈ 𝓝 ((1, 1) : SAdicSymplecticGroup F S0 n) from h1)
  rw [nhds_pi, Filter.mem_pi] at hr hs
  obtain ⟨Ir, -, tr, htr, er⟩ := hr
  obtain ⟨Is, -, ts, hts, es⟩ := hs
  choose a ha using fun w => bump_re (htr w)
  choose ms hms using fun v => exists_Kvc (hts v)
  obtain ⟨mf, hmf, hmf'⟩ := exists_adelicCongruenceSp_subset_of_nhds_one hf
  let J : Subgroup (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n) :=
    (Subgroup.pi Set.univ fun v : S0 => Kvc n v.1 (ms v)).prod (KfG S0 n mf)
  have Jo : IsOpen (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)) :=
    (isOpen_set_pi Set.finite_univ fun v _ => Kvc_open _).prod (isOpen_adelicCongruenceSp hmf)
  have Jc : IsCompact (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)) :=
    (isCompact_univ_pi fun v => Kvc_compact _).prod (isCompact_adelicCongruenceSp mf)
  have key : ∀ x : GA F S0 n, (∏ w, a w (x.1.1 w)) *
      (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)).indicator 1 (x.1.2, x.2) ≠ 0 →
      (∀ w, a w (x.1.1 w) ≠ 0) ∧ (x.1.2, x.2) ∈ J := fun x hx =>
    ⟨fun w => Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hx) w (Finset.mem_univ _),
      Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul hx)⟩
  refine ⟨fun g => (∏ w, a w (g.1.1 w)) * (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)).indicator 1 (g.1.2, g.2),
    ⟨fun w g => a w g, J, fun w => (ha w).1, Jo, Jc, fun g => ?_⟩, ?_, ?_, fun x => ?_, ?_, fun x hx => ?_, ?_⟩
  · by_cases h : (g.1.2, g.2) ∈ (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)) <;> simp [h]
  · refine (continuous_finsetProd _ fun w _ => (ha w).2.1.comp (by fun_prop)).mul
      ((IsClopen.continuous_indicator ⟨Jc.isClosed, Jo⟩ continuous_const).comp (by fun_prop))
  · refine HasCompactSupport.intro' (K := ((Set.univ.pi fun w => tsupport (a w)) ×ˢ (Prod.fst '' (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)))) ×ˢ
      (Prod.snd '' (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)))) ?_ ?_ fun x hx => ?_
    · exact ((isCompact_univ_pi fun w => (ha w).2.2.1).prod (Jc.image continuous_fst)).prod
        (Jc.image continuous_snd)
    · exact (((isCompact_univ_pi fun w => (ha w).2.2.1).prod (Jc.image continuous_fst)).prod
        (Jc.image continuous_snd)).isClosed
    · by_contra h
      obtain ⟨k1, k2⟩ := key x h
      exact hx ⟨⟨fun w _ => subset_tsupport _ (k1 w), _, k2, rfl⟩, _, k2, rfl⟩
  · exact mul_nonneg (Finset.prod_nonneg fun w _ => (ha w).2.2.2.1 _)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  · have : ((1 : GA F S0 n).1.2, (1 : GA F S0 n).2) ∈ (J : Set (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)) := J.one_mem
    beta_reduce
    rw [Set.indicator_of_mem this]
    simp [(ha _).2.2.2.2.1]
  · obtain ⟨k1, k2⟩ := key x hx
    exact e1 ⟨e2 ⟨er fun w _ => (ha w).2.2.2.2.2 _ (k1 w), es fun v _ => hms v _ (k2.1 v trivial)⟩,
      hmf' _ k2.2⟩
  · filter_upwards [(isOpen_adelicCongruenceSp hmf).mem_nhds (KfG S0 n mf).one_mem] with h hh x
    have hJ : ((1, h) : GS F S0 n × FiniteAdelicSymplecticGroup F S0 n) ∈ J := ⟨one_mem _, hh⟩
    have : (((1, h) * x : GA F S0 n).1.2, ((1, h) * x : GA F S0 n).2) = (1, h) * (x.1.2, x.2) := rfl
    rw [this]
    congr 1
    · simp
    · by_cases hx : (x.1.2, x.2) ∈ J
      · rw [Set.indicator_of_mem (J.mul_mem hJ hx), Set.indicator_of_mem hx]; rfl
      · rw [Set.indicator_of_notMem (fun h => hx ((J.mul_mem_cancel_left hJ).1 h)), Set.indicator_of_notMem hx]
end SymplecticTransfer.WhittakerL2Bounds
end
end
