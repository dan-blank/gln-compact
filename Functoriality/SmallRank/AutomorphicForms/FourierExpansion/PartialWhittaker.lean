import Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.Abstract
import Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.GeneralLinear
import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.Main
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals CellEstimates.MirabolicSeriesAndConstantTerms
open SymplecticTransfer.IteratedFiniteDifferences (AA)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {b c : Fin n}
  {χ : AddChar (AA F S0) ℂ} {Φ : GG F S0 n → ℂ}
variable (F S0 n) in
def νV (k : ℕ) : Measure (ColumnUnipotentRadical n F S0 k) := (e1Quot (F := F) (S0 := S0) (wV n k)).choose
variable (F S0 n) in
def UnipotentColumnFundamentalDomain (k : ℕ) : Set (ColumnUnipotentRadical n F S0 k) := (e1Quot (F := F) (S0 := S0) (wV n k)).choose_spec.choose
theorem qV (k : ℕ) : IsQ (ΓL F S0 (Fin n)) (ColumnUnipotentRadical n F S0 k) (νV n F S0 k) (UnipotentColumnFundamentalDomain n F S0 k) :=
  (e1Quot (F := F) (S0 := S0) (wV n k)).choose_spec.choose_spec.1
def PartialWhittakerFunction (χ : AddChar (AA F S0) ℂ) (k : ℕ) (Φ : GG F S0 n → ℂ) (g : GG F S0 n) : ℂ :=
  ∫ u in UnipotentColumnFundamentalDomain n F S0 k, Φ (u.1 * g) * conj (χ (sA u.1)) ∂νV n F S0 k
def Aut (Φ : GG F S0 n → ℂ) : Prop := Continuous Φ ∧ ∀ γ g, Φ (rationalToAdelicGL₃ γ * g) = Φ g
def Cusp (Φ : GG F S0 n → ℂ) : Prop := ∀ b : Fin n, (∃ c, b < c) → ∀ ν E,
  IsQ (ΓL F S0 (Fin n)) (adelicUnipotentRadicalGL F S0 (Fin n) (CuspFormDecay.wc b)) ν E → ∀ g, ∫ u in E, Φ (u.1 * g) ∂ν = 0
instance secondCountable_adelicGL : SecondCountableTopology (GG F S0 n) := inferInstanceAs (SecondCountableTopology (_ × _))
instance firstCountable_adelicGL : FirstCountableTopology (GG F S0 n) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
def Rep (k : ℕ) (R : Set (GL (Fin n) F)) : Prop :=
  (∀ r ∈ R, r ∈ rowGrp n k F) ∧ ∀ p ∈ rowGrp n k F, ∃! r, r ∈ R ∧ p * r⁻¹ ∈ rowGrp n 0 F
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover
open SymplecticTransfer.IteratedFiniteDifferences (adeleFinitePart)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
theorem down {x : Fin n → ℝ} {M : ℝ} (hM : 1 ≤ M) (h : ∀ b c : Fin n, (c : ℕ) = b + 1 → x b ≤ M * x c)
    (hl : ∀ i : Fin n, (i : ℕ) + 1 = n → x i ≤ M) (i : Fin n) : x i ≤ M ^ n := by
  have : ∀ d, ∀ i : Fin n, (i : ℕ) + d + 1 = n → x i ≤ M ^ (d + 1) := fun d => by
    induction d with
    | zero => exact fun i e => by simpa using hl i e
    | succ d ih => exact fun i e => (h i ⟨i + 1, by omega⟩ rfl).trans (by
        rw [pow_succ']; exact mul_le_mul_of_nonneg_left (ih _ (by simp; omega)) (by linarith))
  exact (this (n - 1 - i) i (by have := i.2; omega)).trans (pow_le_pow_right₀ hM (by have := i.2; omega))
theorem sum_count {X : Type} {h : X → ℝ} (h0 : ∀ x, 0 < h x) {C : ℝ} {e : ℕ}
    (hc : ∀ A : ℝ, 1 ≤ A → {x | h x ≤ A}.Finite ∧ (Set.ncard {x | h x ≤ A} : ℝ) ≤ C * A ^ e) :
    Summable fun x => (h x ^ (e + 2))⁻¹ := by
  classical
  have s : Summable fun j : ℕ => C * 2 ^ (e + 2) * ((j : ℝ) ^ 2)⁻¹ := (Real.summable_nat_pow_inv.2 one_lt_two).mul_left _
  have C0 : 0 ≤ C := by simpa using (Nat.cast_nonneg _).trans (hc 1 le_rfl).2
  rw [← (hc 1 le_rfl).1.summable_compl_iff]
  refine summable_of_sum_le (c := ∑' j : ℕ, C * 2 ^ (e + 2) * ((j : ℝ) ^ 2)⁻¹) (fun x => inv_nonneg.2 (pow_pos (h0 _) _).le)
    fun u => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => ⌈h x.1⌉₊) (t := u.image fun x => ⌈h x.1⌉₊)
    fun x hx => Finset.mem_image_of_mem _ hx]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) (s.sum_le_tsum _ fun j _ => by positivity)
  obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hj
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hy ▸ Nat.one_le_ceil_iff.2 (h0 _)
  refine (Finset.sum_le_card_nsmul _ _ (((j / 2 : ℝ) ^ (e + 2))⁻¹) fun x hx => ?_).trans ?_
  · have a := Nat.ceil_lt_add_one (h0 x.1).le
    rw [(Finset.mem_filter.1 hx).2] at a
    have b : 1 < h x.1 := not_le.1 x.2
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  · have : ((u.filter fun x => ⌈h x.1⌉₊ = j).card : ℝ) ≤ C * j ^ e := by
      refine le_trans (Nat.cast_le.2 ?_) (hc j j1).2
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard_of_injOn Subtype.val (fun x hx => by
        have := (Finset.mem_filter.1 hx).2
        show h x.1 ≤ j
        rw [← this]; exact Nat.le_ceil _) Subtype.val_injective.injOn (hc j j1).1
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq ?_
    rw [div_pow]; field_simp; ring
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover EisensteinContinuation.K LocalHarmonicAnalysis.CuspFormDecay
open CellEstimates.MirabolicSeriesAndConstantTerms (elem rowGrp Col)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {b c : Fin n}
  {Φ : GG F S0 n → ℂ} {χ : AddChar (AA F S0) ℂ}
def Good (Φ : GG F S0 n → ℂ) : Prop := (∀ᶠ y in 𝓝 (1 : GG F S0 n), pI y.1 = 1 → ∀ g, Φ (g * y) = Φ g) ∧
  ∀ j : ℕ, ∃ B ε0 : ℝ, 0 ≤ B ∧ 0 < ε0 ∧ ∀ g (ε : ℝ) (l : List (GG F S0 n)), 0 ≤ ε → ε ≤ ε0 → l.length = j →
    (∀ y ∈ l, y ∈ ArchimedeanSubgroupGL _ F S0 ∧ dL y⁻¹ ≤ ε) → ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => Φ (g * y)) 1‖ ≤ B * ε ^ j
theorem Good.W (h : IsNondegenerateAdeleCharacter₂ χ) (hc : Continuous Φ) (hΦ : Good Φ) (k) : Good (PartialWhittakerFunction χ k Φ) := by
  refine ⟨hΦ.1.mono fun y hy h1 g => by simp only [PartialWhittakerFunction, ← mul_assoc, hy h1], fun j => ?_⟩
  obtain ⟨B, ε0, B0, e0, H⟩ := hΦ.2 j
  refine ⟨B, ε0, B0, e0, fun g ε l a1 a2 a3 a4 => ?_⟩
  simp only [PartialWhittakerFunction]
  rw [(iteratedDifference_integral (k := fun y (u : ColumnUnipotentRadical n F S0 k) => Φ (u.1 * (g * y)) * conj (χ (sA u.1))) (fun y => (qV k).integrableOn ((hc.comp (continuous_subtype_val.mul continuous_const)).mul
    (Complex.continuous_conj.comp (h.cont.comp (sA_cont.comp continuous_subtype_val))))) _ 1).2]
  refine ConstantTermBlocks.SymplecticTransfer.IsQ.norm_le (qV k) (.of_forall fun u => ?_)
  simp only [← mul_assoc]
  rw [iteratedDifference_mul_const (f := fun y => Φ (u.1 * g * y)), norm_mul, Complex.norm_conj, h.nrm, mul_one]
  exact H _ ε l a1 a2 a3 a4
def el (hbc : (c : ℕ) = b + 1) (x : AA F S0) : GL (Fin n) (AA F S0) := elem (p := b) (q := c) (Fin.lt_def.2 (by omega)) x
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate ENNReal
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open CellEstimates.MirabolicSeriesAndConstantTerms (rowGrp Col NN map_rowGrp)
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ Δ V U' : Subgroup H} [Countable Δ] {μ : Measure H}
  [μ.IsMulLeftInvariant] [SFinite μ] {D : Set H}
theorem lintegral_average_fundamentalDomain [LocallyCompactSpace V] (hD : IsFundamentalDomain Δ D μ) {ν E} (q : IsQ Δ V ν E)
    (hn : ∀ δ ∈ Δ, ∀ u, u ∈ V ↔ δ * u * δ⁻¹ ∈ V) {f : H → ℝ≥0∞} (hm : Measurable f)
    (hf : ∀ δ ∈ Δ, ∀ z, f (δ * z) = f z) : ∫⁻ z in D, ∫⁻ e in E, f (e.1 * z) ∂ν ∂μ = ∫⁻ z in D, f z ∂μ := by
  obtain ⟨D0, m0, e0, hD0⟩ := fd_meas hD
  rw [← setLIntegral_congr e0, ← setLIntegral_congr e0]
  have := q.1
  have := q.isRight
  have : ν.IsInvInvariant := haar_inv_of_right ν
  obtain ⟨κ, r, hr⟩ := PoincareSeriesBound.exists_repsOf Δ V
  have := hr.countable
  set g := D0.indicator f with hg
  have gm : Measurable g := hm.indicator m0
  rw [← lintegral_indicator m0 f, ← unfold_lint hD0 q.2.1 q.2.2.1 hr gm]
  have a2 : ∀ᵐ y ∂μ, ∀ᵐ e ∂ν, ∃! δ : Δ, δ • (e.1 * y) ∈ D0 := by
    obtain ⟨B, b1, b2, b3⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_unique hD0))
    have hc : Continuous fun p : H × V => p.2.1 * p.1 := by fun_prop
    have : ∀ᵐ y ∂μ, ∀ᵐ e ∂ν, e.1 * y ∉ B := by
      rw [Measure.ae_ae_comm (p := fun (y : H) (e : V) => e.1 * y ∉ B) (hc.measurable b2.compl)]
      exact ae_of_all _ fun e => (measurePreserving_mul_left μ e.1).quasiMeasurePreserving.ae
        (measure_eq_zero_iff_ae_notMem.1 b3)
    filter_upwards [this] with y hy
    filter_upwards [hy] with e he
    exact by_contra fun h => he (b1 h)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae a2] with y h2
  have cm : ∀ δ : H, Measurable fun e : V => g (δ * (e.1 * y)) := fun δ => gm.comp (by fun_prop)
  have l1 : ∀ k, ∫⁻ x, g (x.1 * (r k * y)) ∂ν =
      ∑' δ : Δ.subgroupOf V, ∫⁻ e in E, g (δ.1.1 * r k * (e.1 * y)) ∂ν := fun k => by
    have q' := q.iso (Γ' := Δ) (conjSubgroupEquiv₂ (r k) (hn _ (hr.1 k))) fun u => conj_mem_iff (hr.1 k) _
    have p2 := q'.meas_eq q
    let φ := (conjSubgroupEquiv₂ (r k) (hn _ (hr.1 k))).toHomeomorph
    have p3 : IsFundamentalDomain (Δ.subgroupOf V) (φ '' E) ν := p2 ▸ q'.2.1
    rw [p3.lintegral_eq_tsum'']
    refine tsum_congr fun δ => ?_
    conv_lhs => rw [← show ν.map φ = ν from p2]
    rw [φ.measurableEmbedding.restrict_map, φ.measurableEmbedding.lintegral_map, φ.injective.preimage_image]
    refine lintegral_congr fun e => ?_
    change g (δ.1.1 * (r k * e.1 * (r k)⁻¹) * _) = _
    simp [mul_assoc]
  simp only [l1]
  refine Eq.trans ?_ (ENNReal.tsum_prod' (f := fun c => ∫⁻ e in E, g ((hr.equiv c).1 * (e.1 * y)) ∂ν))
  rw [hr.equiv.tsum_eq fun δ : Δ => ∫⁻ e in E, g (δ.1 * (e.1 * y)) ∂ν,
    ← lintegral_tsum fun δ : Δ => (cm δ.1).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h2] with e ⟨δ, d1, d2⟩
  refine ((tsum_eq_single δ fun δ' h => Set.indicator_of_notMem (fun h' => h (d2 δ' h')) f).trans ?_).symm
  exact (Set.indicator_of_mem d1 _).trans (hf _ δ.2 _)
end abs
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {b c : Fin n}
  {Φ : GG F S0 n → ℂ} {χ : AddChar (AA F S0) ℂ}
def em (g : GG F S0 n) : Matrix (Fin n) (Fin n) (AA F S0) := of fun i j => en g i j
variable [NeZero n]
variable (F S0 n) in
def ΓR (k : ℕ) : Subgroup (NormOneAdelicGL F S0 n) := ((rowGrp n k F).map (rationalPointsGLHom S0)).subgroupOf _
theorem ΓR_le (k) : ΓR n F S0 k ≤ (ΓL F S0 _).subgroupOf (G1 F S0 _) := fun g ⟨γ, _, e⟩ => mem_ΓL.2 ⟨γ, e⟩
instance (k) : Countable (ΓR n F S0 k) := (Subgroup.inclusion_injective (ΓR_le k)).countable
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ENNReal NNReal
noncomputable section
namespace LocalHarmonicAnalysis.PoissonWeilSplitting
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Red LocalHarmonicAnalysis.Four WhittakerFunctionals SymplecticTransfer.AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
abbrev X (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) := Fin n → AA F S0
instance (priority := high) : MeasurableSpace (X F S0 n) := borel _
instance : BorelSpace (X F S0 n) := ⟨rfl⟩
abbrev Y (n : ℕ) (T : Finset (Pf F S0)) :=
  (InfinitePlace F → Fin n → ℝ) × (∀ v : S0, Fin n → Fv F v.1) × ∀ v : T, Fin n → Fv F v.1.1
instance bY1 : BorelSpace (InfinitePlace F → Fin n → ℝ) := Pi.borelSpace
instance bY2 : BorelSpace (∀ v : S0, Fin n → Fv F v.1) := Pi.borelSpace
instance bY3 (T : Finset (Pf F S0)) : BorelSpace (∀ v : T, Fin n → Fv F v.1.1) := Pi.borelSpace
instance bY4 (T : Finset (Pf F S0)) : BorelSpace ((∀ v : S0, Fin n → Fv F v.1) × ∀ v : T, Fin n → Fv F v.1.1) :=
  Prod.borelSpace
instance bY (T : Finset (Pf F S0)) : BorelSpace (Y n T) := Prod.borelSpace
def productVectorMeasure (n : ℕ) (T : Finset (Pf F S0)) : Measure (Y n T) :=
  (Measure.pi fun _ => volume).prod ((Measure.pi fun v => integralVectorHaar n v.1).prod (Measure.pi fun v => integralVectorHaar n v.1.1))
instance (T : Finset (Pf F S0)) : (productVectorMeasure n T).IsAddHaarMeasure := by
  have : (Measure.pi fun _ : InfinitePlace F => (volume : Measure (Fin n → ℝ))).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  have : (Measure.pi fun v : S0 => integralVectorHaar n v.1).IsAddHaarMeasure := inferInstance
  have : (Measure.pi fun v : T => integralVectorHaar n v.1.1).IsAddHaarMeasure := inferInstance
  have : ((Measure.pi fun v : S0 => integralVectorHaar n v.1).prod (Measure.pi fun v : T => integralVectorHaar n v.1.1)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact Measure.prod.instIsAddHaarMeasure _ _
abbrev SR (F : Type) [Field F] [NumberField F] (S0 : Finset (Pl F)) (n : ℕ) :=
  (InfinitePlace F → SchwartzMap (Fin n → ℝ) ℂ) × ∀ v : S0, SchwartzBruhatSpace n v.1
variable (ΦR : SR F S0 n) (Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1)
variable {Φ} {T : Finset (Pf F S0)} (hT : ∀ v ∉ T, (Φ v).1 = integralVectorIndicator n v.1)
include hT
end LocalHarmonicAnalysis.PoissonWeilSplitting
end
end
