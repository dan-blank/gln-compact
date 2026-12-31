import Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
import Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Pointwise
open MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace DedekindConjecture.LatticeSpectralExpansion
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel
theorem cnt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [SecondCountableTopology E] {ι : Type}
    {b : ι → E} (hb : Orthonormal ℂ b) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 2)) (fun i j h => ?_)
    (fun _ => Metric.isOpen_ball) fun i => Metric.nonempty_ball.2 (by norm_num)
  refine Metric.ball_disjoint_ball ?_
  have h1 := norm_sub_sq (𝕜 := ℂ) (b i) (b j)
  rw [hb.2 h, hb.1, hb.1] at h1
  rw [dist_eq_norm]
  simp only [map_zero] at h1
  nlinarith [norm_nonneg (b i - b j)]
theorem basis {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (π : UnitaryContinuousRep H)
    (h1 : ∀ Z, π.IsClosedInvariant Z → Z ≠ ⊥ → ∃ Z' ≤ Z, π.IrrSub Z')
    (h2 : ∀ Z Z', π.IrrSub Z → π.IrrSub Z' → Z ≠ Z' → Z ⟂ Z') :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ π.E), ∀ i, ∃ Z, π.IrrSub Z ∧ b i ∈ Z := by
  have e : ∀ Z : {Z // π.IrrSub Z}, ∃ s : Set Z.1, Nonempty (HilbertBasis s ℂ Z.1) := fun Z => by
    have := Z.2.1.1.completeSpace_coe
    obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ Z.1
    exact ⟨s, ⟨b⟩⟩
  choose s hs using e
  let b := fun Z => (hs Z).some
  have of : OrthogonalFamily ℂ (fun Z : {Z // π.IrrSub Z} => Z.1) fun Z => Z.1.subtypeₗᵢ :=
    OrthogonalFamily.of_pairwise fun Z Z' h => h2 _ _ Z.2 Z'.2 fun e => h (Subtype.ext e)
  have on := of.orthonormal_sigma_orthonormal fun Z => (b Z).orthonormal
  refine ⟨_, HilbertBasis.mkOfOrthogonalEqBot on (eq_bot_iff.2 fun x hx => ?_), fun i => ⟨i.1.1, i.1.2, ?_⟩⟩
  · by_contra x0
    obtain ⟨V, le, hV⟩ := h1 _ (π.cyc_ci x) ((Submodule.ne_bot_iff _).2 ⟨x, π.mem_cyc x, x0⟩)
    have : x ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      have := (innerSL ℂ x ∘L V.subtypeL).hasSum ((b ⟨V, hV⟩).hasSum_repr ⟨u, hu⟩)
      refine this.unique ((congrArg (HasSum · _) (funext fun i => ?_)).mp hasSum_zero)
      have := (Submodule.mem_orthogonal' _ _).1 hx _ (Submodule.subset_span ⟨⟨⟨V, hV⟩, i⟩, rfl⟩)
      rw [map_smul]
      exact (smul_eq_zero_of_right _ this).symm
    exact hV.2.1 (eq_bot_iff.2 ((le_inf le_rfl (le.trans (UnitaryContinuousRep.cyc_le hV.1.orth this))).trans
      V.inf_orthogonal_eq_bot.le))
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]; exact Subtype.prop _
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {a b u : H → ℂ}
def IsContinuousCompactSupport₇ (a : H → ℂ) : Prop := Continuous a ∧ HasCompactSupport a
theorem IsContinuousCompactSupport₇.int (h : IsContinuousCompactSupport₇ a) : Integrable a μ := h.1.integrable_of_hasCompactSupport h.2
theorem IsContinuousCompactSupport₇.cv (h : IsContinuousCompactSupport₇ a) (h' : IsContinuousCompactSupport₇ b) : IsContinuousCompactSupport₇ (cv μ a b) := by
  have : μ.IsInvInvariant := haar_inv_of_right μ
  have : LG H := {}
  have : IsTwoSidedHaarMeasure μ := {}
  exact SimpleTraceFormula.BruhatQuotientIntegral.continuous_hasCompactSupport_integral_mul h h'
theorem cuspFn_conv (hc : ∀ U ∈ 𝒩, IsClosed (U : Set H)) (hu : IsContinuousCompactSupport₇ u) (hb : IsContinuousCompactSupport₇ b) (h : CuspFn 𝒩 b) :
    CuspFn 𝒩 (cv μ u b) := fun U hU ν hν x z => by
  simp only [cv]
  rw [integral_integral_swap_of_hasCompactSupport (f := fun (t : U) y => u y * b (y⁻¹ * (x * t.1 * z)))
    (by have := hu.1; have := hb.1; simp only [Function.uncurry_def]; fun_prop)]
  · simp only [integral_const_mul, ← mul_assoc, h U hU ν hν, mul_zero, integral_zero]
  · refine HasCompactSupport.intro (((hc U hU).isClosedEmbedding_subtypeVal.isCompact_preimage
      ((((isCompact_singleton (x := x⁻¹)).mul hu.2).mul hb.2).mul (isCompact_singleton (x := z⁻¹)))).prod hu.2)
      fun p hp => not_not.1 fun e => hp ?_
    have e := mul_ne_zero_iff.1 e
    exact ⟨⟨_, ⟨_, ⟨_, rfl, _, subset_tsupport _ e.1, rfl⟩, _, subset_tsupport _ e.2, rfl⟩, _, rfl,
      by simp [mul_assoc]⟩, subset_tsupport _ e.1⟩
variable (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite)
def fn (h : IsContinuousCompactSupport₇ a) (v : (LC 𝒩 hD).E) (g : H) : ℂ := ev (cuspidalL2Space_closed_invariant hD) h.1 h.2 g v
include hΓ
theorem fn_mem (h : IsContinuousCompactSupport₇ a) (v : (LC 𝒩 hD).E) :
    ∃ m : fn hD h v ∈ C2S Γ μ D 𝒩, jH (cuspidalL2Space_closed_invariant hD) ⟨_, m⟩ = Op (LC 𝒩 hD) μ a v := by
  obtain ⟨m, e⟩ := ev_mem (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) hD hΓ h.1 h.2 v
  exact ⟨m, by rw [Op_eq _ h.int]; exact e⟩
theorem fn_j (h : IsContinuousCompactSupport₇ a) (f : C2S Γ μ D 𝒩) (g) : fn hD h (jH _ f) g = ∫ x, a x * f.1 (g * x) ∂μ :=
  ev_j _ hD hΓ h.1 h.2 g f
theorem integral_mul_smoothed_eq_conv (hu : IsContinuousCompactSupport₇ u) (h : IsContinuousCompactSupport₇ a) (v : (LC 𝒩 hD).E) (g) :
    ∫ x, u x * fn hD h v (g * x) ∂μ = fn hD (hu.cv (μ := μ) h) v g := by
  obtain ⟨m, e⟩ := fn_mem hD hΓ h v
  obtain ⟨m1, e1⟩ := fn_mem hD hΓ (hu.cv (μ := μ) h) v
  obtain ⟨m2, e2⟩ := fn_mem hD hΓ hu (jH _ ⟨_, m⟩)
  rw [← fn_j hD hΓ hu ⟨_, m⟩]
  have := hilbertEmbedding_injective _ hD (e2.trans (by rw [e1, e, integratedOperator_convolution _ hu.int h.int]; rfl) : _ = jH _ ⟨_, m1⟩)
  exact congrFun (congrArg Subtype.val this) g
theorem fn_ker (h : IsContinuousCompactSupport₇ a) {x} (m : (fun y => conj (AutomorphicKernel Γ a x y)) ∈ C2S Γ μ D 𝒩) (v : (LC 𝒩 hD).E) :
    fn hD h v x = ⟪jH (cuspidalL2Space_closed_invariant hD) ⟨_, m⟩, v⟫_ℂ := by
  refine (denseRange_jH (cuspidalL2Space_closed_invariant hD)).induction_on v
    (isClosed_eq (ev (cuspidalL2Space_closed_invariant hD) h.1 h.2 x).continuous (by fun_prop)) fun f => ?_
  rw [fn_j hD hΓ, integral_eq_setIntegral_kernel hD h.1.measurable f.2.1.measurable f.2.2.1 (EisensteinContinuation.N.integrable_testFunction_mul_translate h.1 h.2 f.2.1 x)]
  refine ((inner_hilbertEmbedding _ _ _).trans (integral_congr_ae ((jH_ae_eq_restrict (cuspidalL2Space_closed_invariant hD) ⟨_, m⟩).mono fun y hy => ?_))).symm
  simp only [hy, Complex.conj_conj, mul_comm]
theorem hs (hf : μ D < ⊤) {ι : Type} {e : ι → (LC 𝒩 hD).E} (he : Orthonormal ℂ e) (ha : IsContinuousCompactSupport₇ a) {C : ℝ}
    (hC : ∀ f ∈ C2 Γ 𝒩 μ D, ∀ g, ‖∫ x, a x * f (g * x) ∂μ‖ ≤ C * (eLpNorm f 2 (μ.restrict D)).toReal) :
    Summable fun i => (eLpNorm (fn hD ha (e i)) 2 (μ.restrict D)).toReal ^ 2 := by
  obtain ⟨M, hM⟩ := hs_bd (cuspidalL2Space_closed_invariant hD) hf (Op (LC 𝒩 hD) μ a) (ev (cuspidalL2Space_closed_invariant hD) ha.1 ha.2)
    (fun v => (fn_mem hD hΓ ha v).imp fun _ h => h.symm) fun v => ⟨C * ‖v‖, fun g =>
      LinearMap.norm_extendOfNorm_apply_le (denseRange_jH _) C (fun f => by rw [norm_hilbertEmbedding]; exact hC _ f.2 g) v⟩
  refine summable_of_sum_le (c := M) (fun _ => sq_nonneg _) fun s => ?_
  have := hM _ _ (he.comp (fun k => (s.equivFin.symm k).1) (Subtype.val_injective.comp s.equivFin.symm.injective))
  refine le_trans (le_of_eq ?_) this
  rw [← Finset.sum_coe_sort, ← s.equivFin.symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨m, e'⟩ := fn_mem hD hΓ ha (e (s.equivFin.symm k))
  rw [Function.comp_apply, ← e', norm_hilbertEmbedding]
theorem op_mem {Z} (hZ : (LC 𝒩 hD).IsClosedInvariant Z) (ha : Integrable a μ) {v} (hv : v ∈ Z) : Op (LC 𝒩 hD) μ a v ∈ Z := by
  have := hZ.hop
  rw [← Z.orthogonal_orthogonal, Submodule.mem_orthogonal, Op_eq _ ha]
  intro w hw
  refine (integral_inner ((LC 𝒩 hD).op_int ha v) w).symm.trans ?_
  have : ∀ x, ⟪w, (LC 𝒩 hD).ρ x v⟫_ℂ = 0 := fun x => (Submodule.mem_orthogonal' _ _).1 hw _ (hZ.2 x v hv)
  simp only [inner_smul_right, this, mul_zero, integral_zero]
theorem fn_in {σ} (hσ : ClosedInv Γ 𝒩 μ D σ) (ha : IsContinuousCompactSupport₇ a) {v : (LC 𝒩 hD).E} (hv : v ∈ fwd (cuspidalL2Space_closed_invariant hD) σ) :
    fn hD ha v ∈ σ := by
  obtain ⟨m, e⟩ := fn_mem hD hΓ ha v
  refine (back_fwd (cuspidalL2Space_closed_invariant hD) hσ.1 hσ).le ((mem_back _ ⟨_, m⟩).2 ?_)
  rw [e]; exact op_mem hD hΓ (fwd_ci _ hD hσ.2.1) ha.int hv
theorem fn_ne {σ} (ha : IsContinuousCompactSupport₇ a) {v : (LC 𝒩 hD).E} (hv : v ∈ fwd (cuspidalL2Space_closed_invariant hD) σ) (h : fn hD ha v ≠ 0) :
    ∃ f ∈ σ, (fun g => ∫ x, a x * f (g * x) ∂μ) ≠ 0 := by
  by_contra n
  refine h (funext fun g => ?_)
  refine Submodule.topologicalClosure_minimal (t := (ev (cuspidalL2Space_closed_invariant hD) ha.1 ha.2 g).ker) _ ?_
    (ContinuousLinearMap.isClosed_ker _) hv
  rintro _ ⟨f, hf, rfl⟩
  exact (fn_j hD hΓ ha f g).trans (congrFun (not_not.1 fun z => n ⟨_, hf, z⟩) g)
end DedekindConjecture.LatticeSpectralExpansion
