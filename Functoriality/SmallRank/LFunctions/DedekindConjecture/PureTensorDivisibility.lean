import Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Functoriality.SmallRank.MeasureTheory.QuotientMeasures.ArchimedeanQuotient
import Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Functoriality.SmallRank.LFunctions.RankinSelbergGL2.MaassMeanValue
import Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.RootExchange
import Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Functoriality.SmallRank.RealGroups.UnitaryExponents.CuspidalMatrixCoefficients
import Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Main
import Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
import Functoriality.SmallRank.RealGroups.GodementSections.QuotientMeasures
import Functoriality.SmallRank.RealGroups.GodementSections.IwasawaCoordinates
import Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegral
import Functoriality.SmallRank.RealGroups.UnitaryExponents.SchurTest
import Functoriality.SmallRank.Adeles.ThetaSums.MellinTransforms
import Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Functoriality.SmallRank.RealGroups.JacquetIntegrals.Injectivity
import Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp RP CP)
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ SmI)
open RankinSelbergTheory (G ArchimedeanGL₃ GF IsSmoothBoundedCuspidal Fix PartialWhittakerCoefficient χb cb pW Adm lift rI)
open RankinSelbergTheory.S1 (rtO cvO)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.pureTensorSpan
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rightTranslate_pureTensor (w : ArchimedeanGL₃ K n → ℂ) (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) (g : G K n) :
    SymplecticTransfer.rt g (pW w W) = pW (rtO g.1 w) fun v => SymplecticTransfer.rt (cp v g.2) (W v) := funext fun h => by
  simp only [SymplecticTransfer.rt, pW, rtO, Prod.fst_mul, Prod.snd_mul, map_mul]
theorem adm_rightTranslate {b} {π : Cusp K (Fin n)} {W : ∀ v : Pl K, GLv (Fin n) v → ℂ} (h : Adm b π W) (a : GF K n) :
    Adm b π fun v => SymplecticTransfer.rt (cp v a) (W v) := by
  refine ⟨fun v => RankinSelbergTheory.rightTranslate_mem_whittakerModel (h.1 v) _, (h.2.and (eventually_localComponent_mem_integral₂ a)).mono fun v c => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := c
  refine ⟨?_, fun k hk g => ?_⟩
  · simp only [SymplecticTransfer.rt, one_mul]
    have := h2 _ h3 1
    rw [one_mul] at this
    exact this.trans h1
  · simp only [SymplecticTransfer.rt]
    rw [mul_assoc, h2 _ (mul_mem hk h3), h2 _ h3]
theorem whittaker_rightTranslate₂ (χ) (k : ℕ) (g : G K n) (φ : G K n → ℂ) : PartialWhittakerCoefficient χ k (SymplecticTransfer.rt g φ) = SymplecticTransfer.rt g (PartialWhittakerCoefficient χ k φ) := funext fun h => by
  simp only [RankinSelbergTheory.PartialWhittakerCoefficient, SymplecticTransfer.rt, mul_assoc]
theorem pure_rightTranslate {b} {π : Cusp K (Fin n)} {ψ w W} (h : Pure b π ψ w W) (g : G K n) :
    Pure b π (SymplecticTransfer.rt g ψ) (rtO g.1 w) fun v => SymplecticTransfer.rt (cp v g.2) (W v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have := (SimpleTraceFormula.soft K n).lgI
  refine ⟨π.rinv _ _ h1, RankinSelbergTheory.L2.smoothCuspidal_rightTranslate h2 g, adm_rightTranslate h3 _, ?_, h5.comp (continuous_mul_const _), fun u hu x => ?_⟩
  · rw [whittaker_rightTranslate₂, h4, rightTranslate_pureTensor]
  · simp only [rtO, mul_assoc, h6 u hu]
theorem test_of {υ : ArchimedeanGL₃ K n → ℂ} (h : SmI υ) : ∃ a, (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a ∧ ∀ x, a (rI x) = υ x := by
  obtain ⟨hs, Φ, hΦ, e⟩ := h
  let L : LocalHarmonicAnalysis.StrongMultiplicityOne₂.ArchimedeanMatrixAlgebra (RP K) (CP K) n →ₗ[ℝ] (RP K → Fin n → Fin n → ℝ) × (CP K → Fin n → Fin n → ℂ) :=
    { toFun := fun M => (fun w i j => M.1 w i j, fun w i j => M.2 w i j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨fun M => Φ (fun w i j => M.1 w i j, fun w i j => M.2 w i j),
    ⟨hΦ.comp (LinearMap.toContinuousLinearMap L).contDiff, ?_⟩, fun x => (e x).symm⟩
  have : (fun g => (fun M : LocalHarmonicAnalysis.StrongMultiplicityOne₂.ArchimedeanMatrixAlgebra (RP K) (CP K) n => Φ (fun w i j => M.1 w i j, fun w i j => M.2 w i j))
      ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).r g)) = υ := funext fun x => (e x).symm
  rw [this]; exact hs
section cv
variable {ν : Measure (ArchimedeanGL₃ K n)} [ν.IsHaarMeasure] {a : LocalHarmonicAnalysis.StrongMultiplicityOne₂.ArchimedeanMatrixAlgebra (RP K) (CP K) n → ℂ}
theorem continuous_archimedeanConv (t : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) {w : ArchimedeanGL₃ K n → ℂ} (hw : Continuous w) :
    Continuous (cvO ν a w) := by
  have := (SimpleTraceFormula.soft K n).lgI
  have c := continuous_parametric_integral_of_continuous (μ := ν) (f := fun h x => a (rI x) * w (h * x))
    (s := tsupport fun x : ArchimedeanGL₃ K n => a (rI x))
    (by
      refine ((RankinSelbergTheory.S1.tcc t).comp continuous_snd).mul (hw.comp (continuous_fst.mul continuous_snd))) (RankinSelbergTheory.S1.tcs t)
  convert c using 2 with h
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  simp [image_eq_zero_of_notMem_tsupport hx]
theorem isUnipotentEquivariant_archimedeanConv {b} (w : ArchimedeanGL₃ K n → ℂ) (hw : IsUnipotentEquivariant₂ b w) : IsUnipotentEquivariant₂ b (cvO ν a w) := fun u hu g => by
  simp only [cvO, mul_assoc, hw u hu, mul_left_comm _ (cb b u), integral_const_mul]
theorem pure_archimedeanConv (t : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) {b} {π : Cusp K (Fin n)} (hu : π.Unitary) {ψ w W}
    (h : Pure b π ψ w W) : Pure b π (lift (cvO ν a) ψ) (cvO ν a w) W := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have g := RankinSelbergTheory.S1.goodOp_convolution (ν := ν) t
  exact ⟨g.mem π hu _ h1 h2, g.sc _ h2, h3, by rw [g.wk _ _ _ (RankinSelbergTheory.RootExchange₂.ps_b b) h2, h4, RankinSelbergTheory.RankinSelbergArchimedeanGL2.lift_pureWhittaker g],
    continuous_archimedeanConv t h5, isUnipotentEquivariant_archimedeanConv _ h6⟩
end cv
end DedekindConjecture.pureTensorSpan
end
end
section
open MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.pureTensorSpan
open SymplecticTransfer LocalHarmonicAnalysis EisensteinContinuation.N in
theorem dense_of {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
    {𝒩 : Set (Subgroup H)} {σ P : Submodule ℂ (H → ℂ)} (hσ : CuspRep Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
    (le : P ≤ σ) (hP : IsRightInvariantSpace P) (ne : P ≠ ⊥) {φ} (hφ : φ ∈ σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ₁ ∈ P, (eLpNorm (φ - φ₁) 2 (μ.restrict D)).toReal ≤ ε := by
  have c := hσ.1
  set Q := back c (fwd c P) with hQ
  have ci := back_closed c hD (fwd_ci c hD hP)
  have PQ : P ≤ Q := fun ψ hψ => (mem_back c ⟨ψ, le hψ⟩).2 (Submodule.le_topologicalClosure _ ⟨⟨ψ, le hψ⟩, hψ, rfl⟩)
  have e : Q = σ := (hσ.2.2 Q (back_le c _) ci).resolve_left fun h => ne (le_bot_iff.1 (h ▸ PQ))
  have m : jH c ⟨φ, hφ⟩ ∈ fwd c P := (mem_back c ⟨φ, hφ⟩).1 (show φ ∈ Q by rw [e]; exact hφ)
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, d⟩ := Metric.mem_closure_iff.1 m ε hε
  refine ⟨ψ.1, hψ, ?_⟩
  rw [dist_eq_norm, ← map_sub, norm_hilbertEmbedding] at d
  exact d.le
theorem lc_sum {Y X : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (m : Measure Y)
    [IsFiniteMeasureOnCompacts m] (F : Y → X → ℂ) (hF : IsLocallyConstant F) {C : Set Y} (hC : IsCompact C)
    (h0 : ∀ y ∉ C, F y = 0) : ∃ (R : Finset (X → ℂ)) (c : (X → ℂ) → ℂ), (∀ f ∈ R, ∃ y, F y = f) ∧
      ∀ x, ∫ y, F y x ∂m = ∑ f ∈ R, c f * f x := by
  obtain ⟨T, hT⟩ := hC.elim_finite_subcover (fun y => F ⁻¹' {F y}) (fun y => hF _) (fun y _ => mem_iUnion.2 ⟨y, rfl⟩)
  let V := (T.image F).erase 0
  have hV : ∀ y, F y ≠ 0 → F y ∈ V := fun y hy => by
    have yC : y ∈ C := by_contra fun h => hy (h0 y h)
    obtain ⟨t, ht, e⟩ := mem_iUnion₂.1 (hT yC)
    refine Finset.mem_erase.2 ⟨hy, Finset.mem_image.2 ⟨t, ht, ?_⟩⟩
    exact (show F y = F t from e).symm
  have hms : ∀ f, MeasurableSet (F ⁻¹' {f}) := fun f => (hF _).measurableSet
  have hm : ∀ f ∈ V, m (F ⁻¹' {f}) < ⊤ := fun f hf => by
    refine (measure_mono fun y hy => ?_).trans_lt hC.measure_lt_top
    by_contra h
    have : f = 0 := (show F y = f from hy).symm.trans (h0 y h)
    exact (Finset.mem_erase.1 hf).1 this
  refine ⟨V, fun f => (m.real (F ⁻¹' {f}) : ℂ), fun f hf => ?_, fun x => ?_⟩
  · obtain ⟨t, -, e⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hf).2
    exact ⟨t, e⟩
  have e : (fun y => F y x) = fun y => ∑ f ∈ V, (F ⁻¹' {f}).indicator (fun _ => f x) y := funext fun y => by
    by_cases h : F y = 0
    · rw [h, Finset.sum_eq_zero]
      · rfl
      · intro f hf
        have : y ∉ F ⁻¹' {f} := fun hy => (Finset.mem_erase.1 hf).1 ((show F y = f from hy).symm.trans h)
        exact indicator_of_notMem this _
    · rw [Finset.sum_eq_single (F y)]
      · rw [indicator_of_mem (show y ∈ F ⁻¹' {F y} from rfl)]
      · intro f _ hf
        have : y ∉ F ⁻¹' {f} := fun hy => hf (show F y = f from hy).symm
        exact indicator_of_notMem this _
      · exact fun hn => (hn (hV y h)).elim
  rw [e, integral_finsetSum _ fun f hf => ?_]
  · refine Finset.sum_congr rfl fun f hf => ?_
    rw [integral_indicator_const _ (hms f), Complex.real_smul]
  · exact (integrable_indicator_iff (hms f)).2 (integrableOn_const (hm f hf).ne)
end DedekindConjecture.pureTensorSpan
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp RP CP)
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ SmI LG)
open RankinSelbergTheory (G ArchimedeanGL₃ GF IsSmoothBoundedCuspidal Fix PartialWhittakerCoefficient χb cb pW Adm lift rI)
open RankinSelbergTheory.S1 (rtO cvO)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.pureTensorSpan
theorem prod_int {A B : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A] [Group B] [TopologicalSpace B]
    [MeasurableSpace B] [LG B] (ν : Measure A) [ν.IsHaarMeasure] (m : Measure B) [m.IsHaarMeasure]
    [M : MeasurableSpace (A × B)] [BorelSpace (A × B)] (μ : Measure (A × B)) [μ.IsHaarMeasure] :
    ∃ k : ℂ, ∀ f : A × B → ℂ, Continuous f → HasCompactSupport f → ∫ x, f x ∂μ = k * ∫ y, ∫ x, f (x, y) ∂ν ∂m := by
  have h : M = Prod.instMeasurableSpace := by
    rw [@BorelSpace.measurable_eq (A × B) _ M _, @BorelSpace.measurable_eq (A × B) _ Prod.instMeasurableSpace _]
  subst h
  refine ⟨(Measure.haarScalarFactor μ (ν.prod m) : ℝ), fun f c s => ?_⟩
  refine (congrArg (fun q => ∫ x, f x ∂q) (Measure.isMulLeftInvariant_eq_smul μ (ν.prod m))).trans ?_
  rw [integral_smul_nnreal_measure, integral_prod_symm _ (c.integrable_of_hasCompactSupport s)]
  simp [NNReal.smul_def]
theorem hasCompactSupport_prod_mul_mul {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B] {a : A → ℂ} {b : B → ℂ}
    (ha : HasCompactSupport a) (hb : HasCompactSupport b) (f : A × B → ℂ) :
    HasCompactSupport fun x : A × B => a x.1 * b x.2 * f x := by
  refine HasCompactSupport.intro (ha.isCompact.prod hb.isCompact) fun x hx => ?_
  by_cases h1 : x.1 ∈ tsupport a
  · have h2 : x.2 ∉ tsupport b := fun h2 => hx ⟨h1, h2⟩
    simp [image_eq_zero_of_notMem_tsupport h2]
  · simp [image_eq_zero_of_notMem_tsupport h1]
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem isLocallyConstant_rightTranslate {ψ : G K n → ℂ} (h : IsSmoothBoundedCuspidal ψ) : IsLocallyConstant fun y : GF K n => SymplecticTransfer.rt ((1, y) : G K n) ψ := by
  obtain ⟨U, hU, hf⟩ := h.lev
  have := (SimpleTraceFormula.soft K n).lgF
  refine (IsLocallyConstant.iff_exists_open _).2 fun y₀ => ⟨{y | y₀⁻¹ * y ∈ U}, hU.preimage (continuous_const.mul continuous_id),
    by simp [U.one_mem], fun y hy => funext fun g => ?_⟩
  have := hf _ hy (g * ((1, y₀) : G K n))
  simp only [SymplecticTransfer.rt]
  rw [← this, mul_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)
theorem csup {υ : ArchimedeanGL₃ K n → ℂ} {u : GF K n → ℂ} (hυ : HasCompactSupport υ) (hu : HasCompactSupport u) (f : G K n → ℂ) :
    HasCompactSupport fun x : G K n => υ x.1 * u x.2 * f x :=
  have := (SimpleTraceFormula.soft K n).lgI.toT2Space
  have := (SimpleTraceFormula.soft K n).lgF.toT2Space
  hasCompactSupport_prod_mul_mul hυ hu f
end DedekindConjecture.pureTensorSpan
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp RP CP)
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ SmI LG)
open RankinSelbergTheory (G ArchimedeanGL₃ GF IsSmoothBoundedCuspidal Fix PartialWhittakerCoefficient χb cb pW Adm lift rI)
open RankinSelbergTheory.S1 (rtO cvO)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.pureTensorSpan
theorem integral_product_translate_mem_submodule {A B : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A] [Group B] [TopologicalSpace B]
    [MeasurableSpace B] [LG B] (ν : Measure A) [ν.IsHaarMeasure] (m : Measure B) [m.IsHaarMeasure]
    [M : MeasurableSpace (A × B)] [BorelSpace (A × B)] (μ : Measure (A × B)) [μ.IsHaarMeasure] {a : A → ℂ} {u : B → ℂ}
    {ψ : A × B → ℂ} (ac : Continuous a) (as : HasCompactSupport a) (hu : IsLocallyConstantCompactSupport₂ u) (hψ : Continuous ψ)
    (T : B → A × B → ℂ) (hT : ∀ y g, T y g = ∫ x, a x * ψ (g * (x, y)) ∂ν) (hl : IsLocallyConstant T)
    (P : Submodule ℂ (A × B → ℂ)) (hP : ∀ y, T y ∈ P) :
    (fun g => ∫ x, a x.1 * u x.2 * ψ (g * x) ∂μ) ∈ P := by
  obtain ⟨k, hk⟩ := prod_int ν m μ
  let F : B → A × B → ℂ := fun y => u y • T y
  have hloc : IsLocallyConstant F := hu.1.comp₂ hl fun c f => c • f
  obtain ⟨R, cf, hR, e⟩ := lc_sum m F hloc hu.2.isCompact fun y hy => by
    simp [F, image_eq_zero_of_notMem_tsupport hy]
  have key : (fun g => ∫ x, a x.1 * u x.2 * ψ (g * x) ∂μ) = k • ∑ f ∈ R, cf f • f := funext fun g => by
    have c1 : Continuous fun x : A × B => a x.1 * u x.2 * ψ (g * x) :=
      ((ac.comp continuous_fst).mul (hu.1.continuous.comp continuous_snd)).mul
        (hψ.comp (continuous_const.mul continuous_id))
    rw [hk _ c1 (hasCompactSupport_prod_mul_mul as hu.2 _)]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1
    rw [← e g]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [F, Pi.smul_apply, smul_eq_mul, hT]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    ring
  rw [key]
  refine P.smul_mem _ (P.sum_mem fun f hf' => P.smul_mem _ ?_)
  obtain ⟨y, rfl⟩ := hR f hf'
  exact P.smul_mem _ (hP y)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem Rf_tf_mem_span_pure {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {π : Cusp K (Fin n)} (hu : π.Unitary) {b} {υ : ArchimedeanGL₃ K n → ℂ}
    {u : GF K n → ℂ} (hυ : SmI υ) (hf : IsLocallyConstantCompactSupport₂ u) {ψ w W} (h : Pure b π ψ w W) :
    RightConvolution₄ μ (tf υ u) ψ ∈ Submodule.span ℂ {ψ | ∃ w W, Pure b π ψ w W} := by
  have hs := SimpleTraceFormula.soft K n
  have l1 : LG (ArchimedeanGL₃ K n) := hs.lgI
  let _ : MeasurableSpace (GF K n) := borel _
  have l2 : LG (GF K n) := hs.lgF
  obtain ⟨a, t, ea⟩ := test_of hυ
  let ν : Measure (ArchimedeanGL₃ K n) := Measure.haar
  let m : Measure (GF K n) := Measure.haar
  exact integral_product_translate_mem_submodule ν m μ (hs.smoothInverse υ hυ).1 hυ.1 hf h.2.1.cont (fun y => lift (cvO ν a) (SymplecticTransfer.rt ((1, y) : G K n) ψ))
    (fun y g => by
      rw [RankinSelbergTheory.S1.lift_convolution]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [SymplecticTransfer.rt, ea]
      rw [mul_assoc g, show (((x, 1) : G K n) * (1, y)) = (x, y) from Prod.ext (by simp) (by simp)])
    ((isLocallyConstant_rightTranslate h.2.1).comp (lift (cvO ν a))) _
    fun y => Submodule.subset_span ⟨_, _, pure_archimedeanConv t hu (pure_rightTranslate h _)⟩
end DedekindConjecture.pureTensorSpan
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
open AutomorphicRepresentationsGL (Cusp RP CP)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ SmI LG Gam AdelicUnipotentRadicals Triv)
open RankinSelbergTheory (G ArchimedeanGL₃ GF IsSmoothBoundedCuspidal)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
namespace pureTensorSpan
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rightConvolution_add₂ {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {υ : ArchimedeanGL₃ K n → ℂ} {u : GF K n → ℂ} (hυ : SmI υ) (hf : IsLocallyConstantCompactSupport₂ u)
    {f f' : G K n → ℂ} (c : Continuous f) (c' : Continuous f') :
    RightConvolution₄ μ (tf υ u) (f + f') = RightConvolution₄ μ (tf υ u) f + RightConvolution₄ μ (tf υ u) f' := funext fun g => by
  have hs := SimpleTraceFormula.soft K n
  have := hs.lgA
  have := hs.lgI
  have := hs.lgF
  have hc := (hs.smoothInverse υ hυ).1
  have int : ∀ f : G K n → ℂ, Continuous f → Integrable (fun x => tf υ u x * f (g * x)) μ := fun f c =>
    (((hc.comp continuous_fst).mul (hf.1.continuous.comp continuous_snd)).mul
      (c.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport (csup hυ.1 hf.2 _)
  simp only [RightConvolution₄, Pi.add_apply, mul_add]
  exact integral_add (int f c) (int f' c')
theorem ex_pure (hn : 0 < n) {π : Cusp K (Fin n)} (hu : π.Unitary) (b) : ∃ φ w W, Pure b π φ w W ∧ φ ≠ 0 := by
  obtain ⟨-, si, w, wc, w1, wn, fac⟩ := RankinSelbergTheory.Main.facEx K n π b hn hu
  obtain ⟨W, a, h1⟩ := RankinSelbergTheory.CuspidalMatrixCoefficients.ex_one (b := b) (π := π) fun v => by
    cases b
    · exact RankinSelbergTheory.C4.ψf v ▸ (RankinSelbergTheory.C4.gw RankinSelbergTheory.Main.facEx hn hu v).inv
    · exact RankinSelbergTheory.C4.ψt v ▸ RankinSelbergTheory.C4.gw RankinSelbergTheory.Main.facEx hn hu v
  obtain ⟨φ, m, s, e⟩ := fac π hu si W a
  refine ⟨φ, w, W, ⟨m, s, a, e, wc, wn⟩, fun e0 => ?_⟩
  have := congrFun e ((1, 1) : G K n)
  rw [RankinSelbergTheory.RankinSelbergArchimedeanGL2.pW_inl_of_apply_one w h1, w1, e0] at this
  simp [RankinSelbergTheory.PartialWhittakerCoefficient] at this
end pureTensorSpan
open pureTensorSpan in
theorem smoothedPureTensorsDense_holds : SmoothedPureTensorsDense := fun K _ _ n c μ D π b υ u h0 ht hυ hu φ hφ ε hε => by
  obtain ⟨hn, hc, hμ, hD⟩ := h0
  have hs := SimpleTraceFormula.soft K n
  have := hs.lgA
  have := hs.cnt c
  have := hs.uhA μ hμ
  have br := SimpleTraceFormula.cuspidalSpectrumComparison_of_adelicGroupProperties SimpleTraceFormula.soft (SimpleTraceFormula.smoothedCuspFormsBounded_of_adelicGroupProperties SimpleTraceFormula.soft) K n c μ D hD hn hc
  have rep : SymplecticTransfer.CuspRep (Gam K n c) (AdelicUnipotentRadicals K n) μ D π.1 := (br.1 _).2 ⟨π, rfl, ht⟩
  have un := br.2.1 π ht
  set P := Submodule.span ℂ {ψ | ∃ w W, Pure b π ψ w W} with hP
  have le : P ≤ π.1 := Submodule.span_le.2 fun ψ ⟨w, W, h⟩ => h.1
  have rP : SymplecticTransfer.IsRightInvariantSpace P := fun g f hf => by
    induction hf using Submodule.span_induction with
    | mem x h => obtain ⟨w, W, h⟩ := h; exact Submodule.subset_span ⟨_, _, pure_rightTranslate h g⟩
    | zero => exact P.zero_mem
    | add x y _ _ a b => exact P.add_mem a b
    | smul t x _ a => exact P.smul_mem t a
  have ne : P ≠ ⊥ := by
    obtain ⟨φ₀, w, W, h, z⟩ := ex_pure hn un b
    exact fun e => z ((Submodule.mem_bot ℂ).1 (e ▸ Submodule.subset_span ⟨w, W, h⟩))
  obtain ⟨φ₁, m, d⟩ := dense_of rep hD le rP ne hφ hε
  refine ⟨φ₁, le m, d, ?_⟩
  have key : ∀ f ∈ P, Continuous f ∧ RightConvolution₄ μ (tf υ u) f ∈ P := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x h => obtain ⟨w, W, h⟩ := h; exact ⟨h.2.1.cont, Rf_tf_mem_span_pure hμ un hυ hu h⟩
    | zero =>
      have e : RightConvolution₄ μ (tf υ u) 0 = 0 := funext fun g => by simp [RightConvolution₄]
      exact ⟨continuous_const, by rw [e]; exact P.zero_mem⟩
    | add x y _ _ a b => exact ⟨a.1.add b.1, rightConvolution_add₂ hμ hυ hu a.1 b.1 ▸ P.add_mem a.2 b.2⟩
    | smul t x _ a =>
      refine ⟨a.1.const_smul t, ?_⟩
      have e : RightConvolution₄ μ (tf υ u) (t • x) = t • RightConvolution₄ μ (tf υ u) x := funext fun g => by
        simp only [RightConvolution₄, Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, integral_const_mul]
      exact e ▸ P.smul_mem t a.2
  exact (key _ m).2
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
open AutomorphicRepresentationsGL (RP CP UnitaryMaximalCompact)
open RankinSelbergTheory (G ArchimedeanGL₃ ArchimedeanRowVector IsSec lr adI cb)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.PureTensorZetaConvergence
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {w : RP K}
def Hab (W W' : ArchimedeanGL₃ K n → ℂ) (Φ : ArchimedeanRowVector K (Fin n) → ℂ) (a b : ℝ) (h : ArchimedeanGL₃ K n) : ℝ :=
  ‖W h‖ * ‖W' h‖ * ‖Φ (RankinSelbergTheory.inf (lr (K := K) (h, 1)))‖ * (adI h ^ a + adI h ^ b)
theorem inf_lr_cont : Continuous fun h : ArchimedeanGL₃ K n => RankinSelbergTheory.inf (lr (K := K) (h, 1)) :=
  RankinSelbergTheory.EqualRankIntegral.inf_cont.comp (RankinSelbergTheory.C2.lr_cont.comp (continuous_id.prodMk continuous_const))
theorem Hab_cont {W W' : ArchimedeanGL₃ K n → ℂ} {Φ : ArchimedeanRowVector K (Fin n) → ℂ} {a b : ℝ} (cW : Continuous W) (cW' : Continuous W')
    (cΦ : Continuous Φ) : Continuous (Hab W W' Φ a b) :=
  ((cW.norm.mul cW'.norm).mul (cΦ.comp inf_lr_cont).norm).mul
    ((RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.rpow_const fun x => .inl (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos x).ne').add
      (RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.rpow_const fun x => .inl (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos x).ne'))
theorem schwartz_polynomial_decay_bound (Φ : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (1 + ‖x‖) ^ M * ‖Φ x‖ ≤ C := by
  refine ⟨2 ^ M * (Finset.Iic (M, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) Φ, by positivity, fun x => ?_⟩
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (M, 0)) le_rfl le_rfl Φ x
  simpa using this
end DedekindConjecture.PureTensorZetaConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
open AutomorphicRepresentationsGL (RP CP UnitaryMaximalCompact)
open RankinSelbergTheory (G ArchimedeanGL₃ ArchimedeanRowVector IsSec lr adI cb)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.PureTensorZetaConvergence
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {w : RP K}
theorem norm_zetaIntegrand_le_of_mem_strip (W W' : ArchimedeanGL₃ K n → ℂ) (Φ : ArchimedeanRowVector K (Fin n) → ℂ) {a b : ℝ} {s : ℂ} (ha : a ≤ s.re) (hb : s.re ≤ b) (h : ArchimedeanGL₃ K n) :
    ‖zI W W' Φ s h‖ ≤ Hab W W' Φ a b h := by
  have p := RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos h
  have q : adI h ^ s.re ≤ adI h ^ a + adI h ^ b := by
    have pa : 0 ≤ adI h ^ a := by positivity
    have pb : 0 ≤ adI h ^ b := by positivity
    rcases le_total 1 (adI h) with c | c
    · linarith [Real.rpow_le_rpow_of_exponent_le c hb]
    · linarith [Real.rpow_le_rpow_of_exponent_ge p c ha]
  rw [zI, Hab, norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos p, ← mul_assoc]
  gcongr
end DedekindConjecture.PureTensorZetaConvergence
end
end
