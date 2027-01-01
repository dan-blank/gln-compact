import Functoriality.SmallRank.Adeles.ThetaSums.MellinTransforms
import Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.OrbitIntegralVanishing
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Pointwise
noncomputable section
namespace RankinSelbergTheory.D
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K]
section abs
open SymplecticTransfer EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ Δ V : Subgroup H} [Countable Γ] [Countable Δ] {μ : Measure H}
  [μ.IsMulLeftInvariant] [SFinite μ] {D D' : Set H} {ι : Type} {η : ι → H}
theorem integral_fundamentalDomain_eq_integral_tsum (hD : IsFundamentalDomain Γ D μ) (hD' : IsFundamentalDomain Δ D' μ) (hle : Δ ≤ Γ) (hr : RepsOf Γ Δ η)
    {f : H → ℂ} (hm : Measurable f) (hf : ∀ δ ∈ Δ, ∀ z, f (δ * z) = f z) (hi : ∫⁻ z in D, ∑' i, ‖f (η i * z)‖ₑ ∂μ < ∞) :
    ∫⁻ z in D', ‖f z‖ₑ ∂μ = ∫⁻ z in D, ∑' i, ‖f (η i * z)‖ₑ ∂μ ∧
    IntegrableOn f D' μ ∧ ∫ z in D', f z ∂μ = ∫ z in D, ∑' i, f (η i * z) ∂μ := by
  have := hr.countable
  obtain ⟨h1, h2⟩ := fd_sub hD hle hr
  have m : ∀ i, AEMeasurable (fun z => ‖f (η i * z)‖ₑ) (μ.restrict D) := fun i =>
    (hm.comp (measurable_const_mul _)).enorm.aemeasurable
  have k : ∫⁻ z in D', ‖f z‖ₑ ∂μ = ∫⁻ z in D, ∑' i, ‖f (η i * z)‖ₑ ∂μ := by
    rw [hD'.setLIntegral_eq h1 (fun z => ‖f z‖ₑ) fun γ x => congrArg enorm (hf _ γ.2 x),
      lintegral_iUnion₀ (fun i => hD.nullMeasurableSet_smul _) h2, lintegral_tsum m]
    simp only [lint_smul]
  have hi' : IntegrableOn f D' μ := ⟨hm.aestronglyMeasurable, k.trans_lt hi⟩
  have hI := (hD'.integrableOn_iff h1 (f := f) fun γ x => hf _ γ.2 x).1 hi'
  refine ⟨k, hi', ?_⟩
  rw [hD'.setIntegral_eq h1 fun γ x => hf _ γ.2 x, integral_iUnion_ae (fun i => hD.nullMeasurableSet_smul _) h2 hI,
    integral_tsum (f := fun i z => f (η i * z)) (fun i => (hm.comp (measurable_const_mul _)).aestronglyMeasurable)]
  · simp only [int_smul]
  · rw [← lintegral_tsum m]; exact hi.ne
omit μ in
theorem haar_split {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [LocallyCompactSpace U] (ν : Measure U) [ν.IsHaarMeasure] (e : U × ℝ ≃ₜ H)
    (he : ∀ p q, e (p.1 * q.1, p.2 + q.2) = e p * e q) : ((ν.prod volume).map e).IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map _ e
  toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
  map_mul_left_eq_self g := by
    obtain ⟨p, rfl⟩ := e.surjective g
    rw [Measure.map_map (measurable_const_mul _) e.measurable]
    conv_rhs => rw [← ((measurePreserving_mul_left ν p.1).prod (measurePreserving_add_left volume p.2)).map_eq]
    rw [Measure.map_map e.measurable ((measurable_const_mul _).prodMap (measurable_const_add _))]
    exact congrArg (Measure.map · _) (funext fun q => (he p q).symm)
theorem map_invol [LocallyCompactSpace H] (ν : Measure H) [ν.IsHaarMeasure] (e : H ≃ₜ* H) (he : ∀ x, e (e x) = x) :
    ν.map e = ν := by
  obtain ⟨B, hB, h0⟩ := exists_compact_mem_nhds (1 : H)
  have : ν.Regular := Measure.regular_of_isMulLeftInvariant hB ⟨1, mem_interior_iff_mem_nhds.2 h0⟩ hB.measure_lt_top.ne
  have h := mulEquivHaarChar_trans (φ := e) (ψ := e)
  rw [show e.trans e = .refl H from ContinuousMulEquiv.ext he, mulEquivHaarChar_refl, ← sq] at h
  have h2 := mulEquivHaarChar_smul_map ν e
  rwa [(pow_eq_one_iff_left two_ne_zero).1 h.symm, one_smul] at h2
end abs
variable {n : ℕ} [NeZero n]
theorem lastBasisVector_vecMul_eq_iff_mem_mirabolic {p : GL (Fin n) K} : SymplecticTransfer.eA n K ᵥ* p.val = SymplecticTransfer.eA n K ↔ p ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n (n - 1) K := by
  have hn := NeZero.pos n
  let l : Fin n := ⟨n - 1, by omega⟩
  have e : ∀ j, (SymplecticTransfer.eA n K ᵥ* p.val) j = p.val l j := fun j => by
    rw [vecMul, dotProduct, Finset.sum_eq_single l (fun i _ hi => by
      rw [SymplecticTransfer.eA, if_neg fun e => hi (Fin.ext (by simp only [l]; omega)), zero_mul]) (by simp), SymplecticTransfer.eA,
      if_pos (by simp only [l]; omega), one_mul]
  have k : ∀ j : Fin n, (j : ℕ) + 1 = n ↔ j = l := fun j => by rw [Fin.ext_iff]; simp only [l]; omega
  refine ⟨fun h i j hi _ => ?_, fun h => funext fun j => ?_⟩
  · obtain rfl : i = l := Fin.ext (by have := i.2; simp only [l]; omega)
    rw [← e, h, SymplecticTransfer.eA]; simp only [k]
  · rw [e, h l j le_rfl (Fin.le_def.2 (by have := j.2; simp only [l]; omega)), SymplecticTransfer.eA]; simp only [k]
theorem ex_row {y : Fin n → K} (hy : y ≠ 0) : ∃ a : GL (Fin n) K, SymplecticTransfer.eA n K ᵥ* a.val = y := by
  have hn := NeZero.pos n
  let l : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  let M : Matrix (Fin n) (Fin n) K := ((1 : Matrix _ _ K).updateRow i y).submatrix (Equiv.swap i l) id
  have d : M.det ≠ 0 := by
    have : ((1 : Matrix _ _ K).updateRow i y).det = y i := by rw [← cramer_transpose_apply]; simp
    rw [det_permute, this]
    exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i l)) with h | h <;> simp [h]) hi
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M d, funext fun j => ?_⟩
  rw [vecMul, dotProduct, Finset.sum_eq_single l (fun i _ hi => by
      rw [SymplecticTransfer.eA, if_neg fun e => hi (Fin.ext (by simp only [l]; omega)), zero_mul]) (by simp), SymplecticTransfer.eA,
      if_pos (by simp only [l]; omega), one_mul]
  simp [M]
theorem lastBasisVector_ne_zero : SymplecticTransfer.eA n K ≠ 0 := fun e => by
  have hn := NeZero.pos n
  have := congrFun e ⟨n - 1, by omega⟩
  rw [SymplecticTransfer.eA, if_pos (by simp only; omega)] at this
  exact one_ne_zero this
def rep (ξ : {ξ : Fin n → K // ξ ≠ 0}) : G K n := rationalToAdelicGL₄ K _ (ex_row ξ.2).choose
theorem lr_rat (γ : GL (Fin n) K) (g : G K n) : lr (rationalToAdelicGL₄ K _ γ * g) = act (rv (SymplecticTransfer.eA n K ᵥ* γ.val)) g := by
  rw [lr, act_mul, act_rat]
theorem lr_rep (ξ) (g : G K n) : lr (rep ξ * g) = act (rv ξ.1) g := by rw [rep, lr_rat, (ex_row ξ.2).choose_spec]
theorem reps : SymplecticTransfer.AbstractUnfolding.RepsOf (ΓR K n n) (ΓR K n (n - 1)) rep := by
  refine ⟨fun ξ => L2.mem_ΓR_top.2 ⟨_, rfl⟩, fun γ hγ => ?_⟩
  obtain ⟨γ, rfl⟩ := L2.mem_ΓR_top.1 hγ
  have k : ∀ ξ, rationalToAdelicGL₄ K _ γ * (rep ξ)⁻¹ ∈ ΓR K n (n - 1) ↔ SymplecticTransfer.eA n K ᵥ* γ.val = ξ.1 := fun ξ => by
    rw [rep, ← map_inv, ← map_mul, ΓR, Subgroup.mem_map_iff_mem (fun a b e => Units.ext (Matrix.ext fun i j =>
      (φK K).injective (congrFun (congrFun (congrArg adelicMatrixHom₂ e) i) j))), ← lastBasisVector_vecMul_eq_iff_mem_mirabolic]
    conv_rhs => rw [← (ex_row ξ.2).choose_spec]
    exact ⟨fun e => by simpa using congrArg (· ᵥ* (ex_row ξ.2).choose.val) e, fun e => by
      rw [Units.val_mul, ← vecMul_vecMul, e]; simp⟩
  simp only [k]
  exact ⟨⟨SymplecticTransfer.eA n K ᵥ* γ.val, fun e => lastBasisVector_ne_zero (n := n) (K := K) (by
    have := congrArg (· ᵥ* (γ⁻¹).val) e
    simpa only [vecMul_vecMul, Units.mul_inv, vecMul_one, zero_vecMul] using this)⟩, rfl, fun ξ e => Subtype.ext e.symm⟩
theorem ΓR_le : ΓR K n (n - 1) ≤ ΓR K n n := fun _ ⟨γ, _, e⟩ => L2.mem_ΓR_top.2 ⟨γ, e⟩
def spl : G1 K (Fin n) × ℝ ≃ₜ G K n where
  toFun p := scA (aI p.2) * p.1.1
  invFun g := (pj g, tG g)
  left_inv p := by
    have : tG (scA (aI p.2) * p.1.1) = p.2 := by rw [logNormDet_mul, tG_scA_aI, tG_eq_zero_of_mem_G1, add_zero]
    refine Prod.ext (Subtype.ext ?_) this
    show scA (aI (-tG _)) * _ = _
    rw [this, a_mul, neg_add_cancel, archimedeanScalarIdele_zero, adelicScalar_one, one_mul]
  right_inv := adelicScalar_mul_normOneProj
  continuous_toFun := (a_cont.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)
  continuous_invFun := continuous_normOneProj.prodMk continuous_logNormDet
theorem split (μ : Measure (G K n)) [μ.IsHaarMeasure] (μ₁ : Measure (G1 K (Fin n))) [μ₁.IsHaarMeasure] :
    ∃ c : NNReal, c ≠ 0 ∧ ∀ D₁, SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁ → IsRationalFundamentalDomain n μ (pj ⁻¹' D₁) ∧
      μ.restrict (pj ⁻¹' D₁) = c • ((μ₁.restrict D₁).prod volume).map spl := by
  have := haar_split μ₁ (spl (K := K) (n := n)) fun p q => by
    show scA (aI (p.2 + q.2)) * (p.1.1 * q.1.1) = scA _ * _ * (scA _ * _)
    rw [archimedeanScalarIdele_add, adelicScalar_mul, mul_assoc, mul_assoc, ← mul_assoc p.1.1, ← adelicScalar_comm, mul_assoc]
  obtain ⟨c, c0, rfl⟩ := SymplecticTransfer.haar_eq_smul μ ((μ₁.prod volume).map spl)
  have e : ∀ p, pj (spl p : G K n) = p.1 := fun p => congrArg Prod.fst (spl.left_inv p)
  refine ⟨c, c0, fun D₁ hD => ⟨IsFundamentalDomain.preimage_of_equiv hD ⟨continuous_normOneProj.measurable, ?_⟩
    (e := fun γ => ⟨γ.1.1, L2.mem_ΓR_top.2 γ.2⟩) ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : ΓR K n n => x.1) h)), fun γ => ?_⟩
    fun γ x => ?_, ?_⟩⟩
  · rw [Measure.map_smul c continuous_normOneProj.measurable.aemeasurable, Measure.map_map continuous_normOneProj.measurable spl.measurable, show pj ∘ spl = Prod.fst from funext e]
    exact Measure.smul_absolutelyContinuous.trans Measure.quasiMeasurePreserving_fst.2
  · obtain ⟨δ, h⟩ := L2.mem_ΓR_top.1 γ.2
    exact ⟨⟨⟨_, rat_mem δ⟩, δ, rfl⟩, Subtype.ext h⟩
  · exact (normOneProj_mul _ _).trans (by rw [normOneProj_coe]; rfl)
  · rw [Measure.restrict_smul, spl.measurableEmbedding.restrict_map, Measure.restrict_prod_eq_prod_univ]
    congr 3; ext p; simp [e]
theorem integral_comp_invTranspose (μ₁ : Measure (G1 K (Fin n))) [μ₁.IsHaarMeasure] {D₁} (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁) (F : G K n → ℂ)
    (hF : ∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g) : ∫ g in D₁, F (iT g.1) ∂μ₁ = ∫ g in D₁, F g.1 ∂μ₁ := by
  let e : G1 K (Fin n) ≃ₜ* G1 K (Fin n) := restrictContinuousMulEquiv L2.iTE fun u => by
    rw [mem_normOneSubgroup, mem_normOneSubgroup]; exact ((absDet_adelicInvTranspose u).congr_left.trans inv_eq_one).symm
  have k : ∀ x, x ∈ Γ1 K (Fin n) → e x ∈ Γ1 K (Fin n) := fun x ⟨γ, h⟩ => ⟨rationalInverseTranspose γ, (iT_ratG γ).symm.trans (congrArg iT h)⟩
  have ee : ∀ x, e (e x) = x := fun x => Subtype.ext (adelicInvTranspose_adelicInvTranspose _)
  have h1 := fd_iso e (fun x => ⟨k x, fun h => ee x ▸ k _ h⟩) hD
  have h2 := setInt_iso (μ := μ₁) (D := D₁) e fun g => F g.1
  rw [map_invol μ₁ e ee] at h1 h2
  refine h2.symm.trans (IsFundamentalDomain.setIntegral_eq h1 hD fun γ x => ?_)
  obtain ⟨δ, h⟩ := γ.2
  exact (congrArg F (show (γ • x).1 = rationalToAdelicGL₄ K _ δ * x.1 by rw [h]; rfl)).trans (hF δ x)
theorem unfold {μ : Measure (G K n)} [μ.IsHaarMeasure] {μ₁ : Measure (G1 K (Fin n))} [μ₁.IsHaarMeasure] {D₁ DP} {c : NNReal}
    (hD : IsRationalFundamentalDomain n μ (pj ⁻¹' D₁)) (hc : μ.restrict (pj ⁻¹' D₁) = c • ((μ₁.restrict D₁).prod volume).map spl) (fin : μ₁ D₁ < ∞)
    (hP : IsRationalFundamentalDomain (n - 1) μ DP) {F : G K n → ℂ} (Fc : Continuous F) (Fi : ∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g) {z s : ℂ} (hz : z.re = 0)
    (Fa : ∀ (τ : ℝ) g, F (scA (aI τ) * g) = Complex.exp (z * τ) * F g)
    {Φ : AdelicRowVector K (Fin n) → ℂ} {N k C} (Φc : Continuous Φ) (hN : 0 < N) (hC : Bd N k C Φ) (k1 : nd K (Fin n) < k)
    {h : ℝ → ℝ} (hi : Integrable h) (hh : ∀ (g : G1 K (Fin n)) (τ : ℝ), ‖F g.1‖ * Real.exp (nd K (Fin n) * s.re * τ) *
      ∑' ξ : {ξ : Fin n → K // ξ ≠ 0}, ‖Φ (act (rv ξ.1) (scA (aI τ) * g.1))‖ ≤ h τ) :
    ∫⁻ g in DP, ‖F g * (Φ (lr g) * (ad g : ℂ) ^ s)‖ₑ ∂μ ≤ ENNReal.ofReal (c * μ₁.real D₁ * ∫ τ, ‖h τ‖) ∧
    IntegrableOn (fun g => F g * (Φ (lr g) * (ad g : ℂ) ^ s)) DP μ ∧ ∫ g in DP, F g * (Φ (lr g) * (ad g : ℂ) ^ s) ∂μ =
      c * ∫ g in D₁, F g.1 * E0 Φ (nd K (Fin n) * s + z) g.1 ∂μ₁ := by
  have : IsFiniteMeasure (μ₁.restrict D₁) := ⟨by simpa using fin⟩
  set w := nd K (Fin n) * s + z with hw
  have wr : w.re = nd K (Fin n) * s.re := by simp [hw, hz]
  rw [← wr] at hh
  have ev : ∀ (ξ : {ξ : Fin n → K // ξ ≠ 0}) (p : G1 K (Fin n) × ℝ), F (rep ξ * spl p) * (Φ (lr (rep ξ * spl p)) *
      (ad (rep ξ * spl p) : ℂ) ^ s) = F p.1.1 * Complex.exp (w * p.2) * Φ (act (rv ξ.1) (scA (aI p.2) * p.1.1)) := fun ξ p => by
    rw [lr_rep, rep, Fi, ad_mul, ad_rat, one_mul]
    show F (scA _ * _) * (Φ (act _ (scA _ * _)) * (ad (scA _ * _) : ℂ) ^ s) = _
    rw [Fa, ad_mul, show ad p.1.1 = 1 from mem_normOneSubgroup.1 p.1.2, mul_one, ad_a, Complex.ofReal_exp, Complex.cpow_def_of_ne_zero
      (Complex.exp_ne_zero _), Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), hw, add_mul, Complex.exp_add]
    push_cast; rw [mul_right_comm _ (p.2 : ℂ) s]; ring
  have fc : Continuous fun g : G K n => F g * (Φ (lr g) * (ad g : ℂ) ^ s) :=
    Fc.mul ((Φc.comp (act_cont continuous_const continuous_id)).mul ((continuous_abI_cpow s).comp continuous_adelicDet))
  have sm := fun g => (hC.th hN k1 g).1
  have hI := hi.comp_snd (μ₁.restrict D₁)
  have L : ∫⁻ z in pj ⁻¹' D₁, ∑' ξ, ‖F (rep ξ * z) * (Φ (lr (rep ξ * z)) * (ad (rep ξ * z) : ℂ) ^ s)‖ₑ ∂μ ≤
      ENNReal.ofReal (c * μ₁.real D₁ * ∫ τ, ‖h τ‖) := by
    rw [hc, lintegral_smul_measure, spl.measurableEmbedding.lintegral_map, mul_assoc, ENNReal.ofReal_mul c.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal fin.ne,
      ofReal_integral_norm_eq_lintegral_enorm hi]
    refine mul_le_mul_right (le_trans (lintegral_mono (g := fun p => ‖h p.2‖ₑ) fun p => ?_) (le_of_eq ?_)) _
    · simp only [ev, ← ofReal_norm, norm_mul]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ((sm _).mul_left _), tsum_mul_left, Complex.norm_exp]
      exact ENNReal.ofReal_le_ofReal (le_trans (by simpa using hh p.1 p.2) (le_abs_self _))
    · rw [lintegral_prod _ hI.1.enorm]; simp [mul_comm]
  have U := integral_fundamentalDomain_eq_integral_tsum hD hP ΓR_le reps fc.measurable (by
    rintro _ ⟨γ, a, rfl⟩ g
    rw [Fi, lr_rat, lastBasisVector_vecMul_eq_iff_mem_mirabolic.2 a, ad_mul, ad_rat, one_mul]; rfl) (L.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨U.1.trans_le L, U.2.1, U.2.2.trans ?_⟩
  rw [hc, integral_smul_nnreal_measure, spl.measurableEmbedding.integral_map]
  simp only [ev, tsum_mul_left]
  rw [integral_prod]
  · rw [NNReal.smul_def, Complex.real_smul]
    simp only [E0, ← integral_const_mul (F _)]
    congr 1; refine integral_congr_ae (.of_forall fun g => integral_congr_ae (.of_forall fun τ => ?_))
    simp only [th]; ring
  · refine hI.mono' (Continuous.aestronglyMeasurable (((Fc.comp (continuous_subtype_val.comp continuous_fst)).mul
      (by fun_prop)).mul (th_cont (.const Φc hC hN) k1 spl.continuous))) (.of_forall fun p => le_trans ?_ (hh p.1 p.2))
    rw [norm_mul, norm_mul, Complex.norm_exp]
    exact mul_le_mul (by simp) (norm_tsum_le_tsum_norm (sm _)) (norm_nonneg _) (by positivity)
end RankinSelbergTheory.D
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Pointwise
noncomputable section
namespace RankinSelbergTheory.D
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K]
variable {n : ℕ}
open scoped Matrix.Norms.Operator in
theorem norm_le_of_seminormBound {k B} {φ : G K n → ℂ} (h : RightDerivativesBounded₂ k B φ) (g) : ‖φ g‖ ≤ B := by
  have := h 0 (Nat.zero_le _) g
  rwa [norm_iteratedFDeriv_zero, ← L2.archimedeanMatrix_one₂, L2.localChart_archimedeanMatrix, show ((1, 1) : G K n) = 1 from rfl, mul_one] at this
theorem rightDerivativesBounded_mono {k k' B} {φ : G K n → ℂ} (h : RightDerivativesBounded₂ k B φ) (e : k' ≤ k) : RightDerivativesBounded₂ k' B φ := fun i hi => h i (hi.trans e)
theorem dec_mul {a M m d r : ℝ} {N : ℕ} (a0 : 0 ≤ a) (m0 : 0 < m) (m1 : m ≤ 1) (md : m ≤ d) (h : a ≤ M * m ^ N) (r0 : 0 ≤ r)
    (rN : r ≤ N) : a * d ^ (-r) ≤ M := by
  have : d ^ (-r) ≤ (m ^ N)⁻¹ := (Real.rpow_le_rpow_of_nonpos m0 md (neg_nonpos.2 r0)).trans (by
    rw [← Real.rpow_natCast, ← Real.rpow_neg m0.le]; exact Real.rpow_le_rpow_of_exponent_ge m0 m1 (neg_le_neg rN))
  exact (mul_le_mul_of_nonneg_left this a0).trans ((mul_inv_le_iff₀ (by positivity)).2 h)
variable [NeZero n]
def IsSmallAgainstPowers (F : G K n → ℂ) (r M : ℝ) : Prop := ∀ g, ad g = 1 → ‖F g‖ * mv g ^ (-r) ≤ M ∧ ‖F g‖ * mv (iT g) ^ (-r) ≤ M
theorem sml {φ φ' : G K n → ℂ} {M B' r : ℝ} {N : ℕ} (h : ∀ g, ‖φ g‖ ≤ M * (min 1 (min (dd g) (dd' g))) ^ N)
    (h' : ∀ g, ‖φ' g‖ ≤ B') (r0 : 0 ≤ r) (rN : r ≤ N) : IsSmallAgainstPowers (fun g => φ g * φ' g) r (M * B') := fun g hg => by
  have m0 : 0 < min 1 (min (dd g) (dd' g)) := lt_min one_pos (lt_min (normalizedMinimalVector_pos g) (dd'_pos g))
  have e : ‖φ g * φ' g‖ ≤ M * B' * (min 1 (min (dd g) (dd' g))) ^ N := by
    rw [norm_mul, mul_right_comm]; exact mul_le_mul (h g) (h' g) (norm_nonneg _) ((norm_nonneg _).trans (h g))
  refine ⟨dec_mul (norm_nonneg _) m0 (min_le_left _ _) ((min_le_right _ _).trans ((min_le_left _ _).trans_eq ?_)) e r0 rN,
    dec_mul (norm_nonneg _) m0 (min_le_left _ _) ((min_le_right _ _).trans ((min_le_right _ _).trans_eq ?_)) e r0 rN⟩
  · rw [dd, pj_eq_self_of_ad_eq_one hg]
  · rw [dd', dd, pj_eq_self_of_ad_eq_one (by rw [absDet_adelicInvTranspose, hg, inv_one])]
theorem IsSmallAgainstPowers.ti {F : G K n → ℂ} {r M} (h : IsSmallAgainstPowers F r M) : IsSmallAgainstPowers (fun g => F (iT g)) r M := fun g hg => by
  have := h (iT g) (by rw [absDet_adelicInvTranspose, hg, inv_one])
  rw [adelicInvTranspose_adelicInvTranspose] at this; exact this.symm
theorem exp_abs_int {ε : ℝ} (h : 0 < ε) : Integrable fun τ : ℝ => Real.exp (-ε * |τ|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact .union ((integrableOn_exp_mul_Iic h 0).congr_fun (fun x hx => by simp [abs_of_nonpos (mem_Iic.1 hx)]) measurableSet_Iic)
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos h) 0).congr_fun (fun x hx => by simp [abs_of_pos (mem_Ioi.1 hx)]) measurableSet_Ioi)
theorem theta_sum_le_exp_decay {F : G K n → ℂ} {Φ : AdelicRowVector K (Fin n) → ℂ} {N : ℕ} {r k C M ε σ : ℝ} (hN : 0 < N) (hC : Bd N k C Φ) (hr : nd K (Fin n) < r)
    (hε : 0 < ε) (h1 : r + ε ≤ σ) (h2 : σ + ε ≤ k) (b1 : IsSmallAgainstPowers F r M) (b2 : IsSmallAgainstPowers F k M) (g : G1 K (Fin n)) (τ : ℝ) :
    ‖F g.1‖ * Real.exp (σ * τ) * ∑' ξ : {ξ : Fin n → K // ξ ≠ 0}, ‖Φ (act (rv ξ.1) (scA (aI τ) * g.1))‖ ≤
      (cT K (Fin n) r * N ^ r + cT K (Fin n) k * N ^ k) * C * M * Real.exp (-ε * |τ|) := by
  have C0 := hC.nonneg
  have M0 : 0 ≤ M := le_trans (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (mv_nonneg _) _)) (b1 _ (mem_normOneSubgroup.1 g.2)).1
  have bd : ∀ k', nd K (Fin n) < k' → k' ≤ k → IsSmallAgainstPowers F k' M → (σ - k') * τ ≤ -ε * |τ| → ‖F g.1‖ * Real.exp (σ * τ) *
      ∑' ξ : {ξ : Fin n → K // ξ ≠ 0}, ‖Φ (act (rv ξ.1) (scA (aI τ) * g.1))‖ ≤
        cT K (Fin n) k' * N ^ k' * C * M * Real.exp (-ε * |τ|) := fun k' a b hM e => by
    refine (mul_le_mul_of_nonneg_left ((hC.mono' b).th hN a _).2.1 (by positivity)).trans ?_
    have := zero_le_cT (K := K) (ι := Fin n) k'
    rw [mv_a_pow]
    calc _ = cT K (Fin n) k' * N ^ k' * C * (‖F g.1‖ * mv g.1 ^ (-k')) * (Real.exp (σ * τ) * Real.exp (-k' * τ)) := by ring
      _ ≤ _ := by
        rw [← Real.exp_add]
        gcongr
        exacts [(hM _ (mem_normOneSubgroup.1 g.2)).1, by linarith]
  have := zero_le_cT (K := K) (ι := Fin n) k; have := zero_le_cT (K := K) (ι := Fin n) r
  rcases le_total τ 0 with e | e
  · refine (bd r hr (by linarith) b1 (by rw [abs_of_nonpos e]; nlinarith)).trans ?_
    gcongr; exact le_add_of_nonneg_right (by positivity)
  · refine (bd k (by linarith) le_rfl b2 (by rw [abs_of_nonneg e]; nlinarith)).trans ?_
    gcongr; exact le_add_of_nonneg_left (by positivity)
theorem IsSmallAgainstPowers.up {F : G K n → ℂ} {r M M'} (h : IsSmallAgainstPowers F r M) (e : M ≤ M') : IsSmallAgainstPowers F r M' := fun g hg =>
  ⟨(h g hg).1.trans e, (h g hg).2.trans e⟩
theorem main {μ : Measure (G K n)} [μ.IsHaarMeasure] {μ₁ : Measure (G1 K (Fin n))} [μ₁.IsHaarMeasure] {D₁ DP} {c : NNReal}
    (hD : IsRationalFundamentalDomain n μ (pj ⁻¹' D₁)) (hc : μ.restrict (pj ⁻¹' D₁) = c • ((μ₁.restrict D₁).prod volume).map spl) (fin : μ₁ D₁ < ∞)
    (hP : IsRationalFundamentalDomain (n - 1) μ DP) {F : G K n → ℂ} (Fc : Continuous F) (Fi : ∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g) {z s : ℂ} (hz : z.re = 0)
    (Fa : ∀ (τ : ℝ) g, F (scA (aI τ) * g) = Complex.exp (z * τ) * F g) (Fb : ∀ r ≥ (0 : ℝ), ∃ M, IsSmallAgainstPowers F r M)
    {Φ : AdelicRowVector K (Fin n) → ℂ} (hΦ : RapidDecayWithFourier Φ) (hs : 1 < s.re) :
    IntegrableOn (fun g => F g * (Φ (lr g) * (ad g : ℂ) ^ s)) DP μ ∧ ∫ g in DP, F g * (Φ (lr g) * (ad g : ℂ) ^ s) ∂μ =
      c * ∫ g in D₁, F g.1 * E0c Φ (nd K (Fin n) * s + z) g.1 ∂μ₁ := by
  obtain ⟨Φc, N, hN, hb⟩ := hΦ.1
  have n0 := archimedeanDimension_pos (K := K) (ι := Fin n)
  have p : 0 < nd K (Fin n) * (s.re - 1) / 2 := by have := sub_pos.2 hs; positivity
  set ε := nd K (Fin n) * (s.re - 1) / 2 with hε
  obtain ⟨C, hC⟩ := hb (nd K (Fin n) * s.re + ε)
  obtain ⟨M1, h1⟩ := Fb (nd K (Fin n) + ε) (by linarith)
  obtain ⟨M2, h2⟩ := Fb (nd K (Fin n) * s.re + ε) (by nlinarith)
  have := (unfold hD hc fin hP Fc Fi hz Fa Φc hN hC (s := s) (by nlinarith) ((exp_abs_int p).const_mul _)
    (theta_sum_le_exp_decay hN hC (lt_add_of_pos_right _ p) p (by linarith) le_rfl (h1.up (le_max_left _ _)) (h2.up (le_max_right _ _)))).2
  simpa only [fun g => hΦ.thetaMellin_eq_continuation (w := nd K (Fin n) * s + z) g (by simp [hz]; nlinarith)] using this
theorem gb {F : G K n → ℂ} {Φ : AdelicRowVector K (Fin n) → ℂ} {N : ℕ} {r A M : ℝ} {w : ℂ} (hN : 0 < N) (hr : nd K (Fin n) < r) (h : Bd N r A Φ)
    (h' : Bd N r A (FT Φ)) (b : IsSmallAgainstPowers F r M) (h1 : w.re ≤ r - 1) (h2 : nd K (Fin n) - w.re ≤ r - 1) (g : G1 K (Fin n)) :
    ‖F g.1 * (Ep Φ w g.1 + Ep (FT Φ) (nd K (Fin n) - w) (iT g.1))‖ ≤ 2 * cT K (Fin n) r * N ^ r * M * A := by
  have a := norm_Ep_le h hN hr g.1 h1 (sub_one_lt r)
  have a' := norm_Ep_le (w := nd K (Fin n) - w) h' hN hr (iT g.1) (by simpa using h2) (sub_one_lt r)
  rw [sub_sub_cancel, div_one] at a a'
  obtain ⟨b1, b2⟩ := b _ (mem_normOneSubgroup.1 g.2)
  have := zero_le_cT (K := K) (ι := Fin n) r; have := h.nonneg
  have c : 0 ≤ cT K (Fin n) r * A * N ^ r := by positivity
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add a a')) (norm_nonneg _)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left b1 c, mul_le_mul_of_nonneg_left b2 c]
omit [NeZero n] in
theorem je (hd : Decay) : EqualRankFunctionalEquation₃ := by
  intro K _ _ n μ DP μ₁ D₁ U L x y hn hμ hP hμ₁ hD₁ hU hL
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨c, c0, hc⟩ := split μ μ₁
  obtain ⟨hD, hc⟩ := hc D₁ hD₁
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ₁ D₁ hμ₁ hD₁).1
  have : IsFiniteMeasure (μ₁.restrict D₁) := ⟨by simpa using fin⟩
  have n0 := archimedeanDimension_pos (K := K) (ι := Fin n)
  obtain ⟨k0, hk0⟩ := exists_nat_ge (nd K (Fin n) * (|x| + |y| + 1) + 1)
  obtain ⟨kd, Cd, hCd⟩ := hd K n U k0 hn hU
  have t0 := zero_le_cT (K := K) (ι := Fin n) k0
  refine ⟨c, max k0 kd, c * μ₁.real D₁ * (2 * cT K (Fin n) k0 * L ^ (k0 : ℝ) * |Cd| + 1), by positivity,
    fun φ φ' B B' Φ A z hφ hf hB hφ' hB' hΦ b1 b2 hz ha => ?_⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (norm_le_of_seminormBound hB 1)
  have B0' : 0 ≤ B' := (norm_nonneg _).trans (norm_le_of_seminormBound hB' 1)
  have A0 := b1.nonneg
  let F := fun g => φ g * φ' g
  have Fc : Continuous F := hφ.cont.mul hφ'.cont
  have Fi : ∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g := fun γ g => by simp only [F, hφ.inv, hφ'.inv]
  have Fb : ∀ r ≥ (0 : ℝ), ∃ M, IsSmallAgainstPowers F r M := fun r r0 => by
    obtain ⟨k, C, h⟩ := hd K n U ⌈r⌉₊ hn hU
    obtain ⟨B, hB⟩ := hφ.bd k
    exact ⟨_, sml (h φ B hφ hf hB) (norm_le_of_seminormBound hB') r0 (Nat.le_ceil r)⟩
  let P := fun (s : ℂ) (g : G1 K (Fin n)) => F g.1 * (Ep Φ (nd K (Fin n) * s + z) g.1 +
    Ep (FT Φ) (nd K (Fin n) - (nd K (Fin n) * s + z)) (iT g.1))
  obtain ⟨N, hN, hb⟩ := hΦ.bd
  have loc : ∀ s : ℂ, Continuous (P s) ∧ ∃ b, ∀ s' ∈ Metric.ball s 1, ∀ g, ‖P s' g‖ ≤ b := fun s => by
    set r := nd K (Fin n) * (|s.re| + 2) + 1 with hr
    obtain ⟨C, e1, e2⟩ := hb r
    have a := abs_nonneg s.re; have a1 := le_abs_self s.re; have a2 := neg_abs_le s.re
    have r1 : nd K (Fin n) < r := by nlinarith
    obtain ⟨M, hM⟩ := Fb r (by linarith)
    refine ⟨(Fc.comp continuous_subtype_val).mul ((continuous_thetaMellinPositivePart (.const hΦ.1.1 e1 hN) r1 continuous_subtype_val continuous_const
      fun _ => ?_).add (continuous_thetaMellinPositivePart (.const hΦ.2.1 e2 hN) r1 (continuous_adelicInvTranspose.comp continuous_subtype_val) continuous_const fun _ => ?_)),
      _, fun s' hs g => gb hN r1 e1 e2 hM ?_ ?_ g⟩
    · simp [hz]; nlinarith
    · simp [hz]; nlinarith
    all_goals
      have := abs_lt.1 ((Complex.abs_re_le_norm (s' - s)).trans_lt (mem_ball_iff_norm.1 hs))
      simp [hz] at this ⊢; nlinarith
  have Pi : ∀ s, IntegrableOn (P s) D₁ μ₁ := fun s => let ⟨a, b, e⟩ := loc s
    Integrable.of_bound a.aestronglyMeasurable b (.of_forall (e s (Metric.mem_ball_self one_pos)))
  have Fn : ∀ g, ‖F g‖ ≤ B * B' := fun g => (norm_mul_le _ _).trans (mul_le_mul (norm_le_of_seminormBound hB g) (norm_le_of_seminormBound hB' g) (norm_nonneg _) B0)
  have FI : IntegrableOn (fun g : G1 K (Fin n) => F g.1) D₁ μ₁ :=
    Integrable.of_bound (Fc.comp continuous_subtype_val).aestronglyMeasurable _ (.of_forall fun g => Fn g.1)
  have key : ∀ s : ℂ, (c : ℂ) * ∫ g in D₁, F g.1 * E0c Φ (nd K (Fin n) * s + z) g.1 ∂μ₁ = c * ∫ g in D₁, P s g ∂μ₁ +
      (c * ∫ g in D₁, F g.1 ∂μ₁) * (FT Φ 0 / (nd K (Fin n) * (s - 1) + z) - Φ 0 / (nd K (Fin n) * s + z)) := fun s => by
    rw [mul_assoc, ← mul_add, ← integral_mul_const, ← integral_add (Pi s) (FI.mul_const _)]
    congr 1; refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [E0c, P, tG_eq_zero_of_mem_G1, normOneProj_coe, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [show (nd K (Fin n) : ℂ) * s + z - nd K (Fin n) = nd K (Fin n) * (s - 1) + z by ring]; ring
  have nb : ∀ (f : G1 K (Fin n) → ℂ) (b : ℝ), (∀ g, ‖f g‖ ≤ b) → ‖(c : ℂ) * ∫ g in D₁, f g ∂μ₁‖ ≤ c * μ₁.real D₁ * b := fun f b h => by
    rw [norm_mul, mul_assoc, mul_comm _ b, Complex.norm_real, Real.norm_of_nonneg c.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const fin fun g _ => h g) c.coe_nonneg
  have m0 : 0 ≤ (c : ℝ) * μ₁.real D₁ := by positivity
  refine ⟨fun s => c * ∫ g in D₁, P s g ∂μ₁, Differentiable.const_mul (differentiableOn_univ.1 (holo_int isOpen_univ
    (fun g => Differentiable.differentiableOn ?_) (fun s _ => (loc s).1.aestronglyMeasurable) fun s _ => ?_)) _,
    fun s h1 h2 => ?_, (nb _ _ fun g => Fn g.1).trans ?_, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · exact (((hΦ.1.differentiable_thetaMellinPositivePart _).comp (by fun_prop)).add ((hΦ.2.differentiable_thetaMellinPositivePart _).comp (by fun_prop))).const_mul _
  · obtain ⟨-, b, e⟩ := loc s
    exact ⟨_, integrable_const b, _, Metric.ball_mem_nhds s one_pos, .of_forall fun g s' hs => e s' hs g⟩
  · have a := abs_nonneg x; have a := abs_nonneg y; have a1 := le_abs_self y; have a2 := neg_abs_le x
    have k1 : (k0 : ℝ) ≤ (max k0 kd : ℕ) := Nat.cast_le.2 (le_max_left _ _)
    refine (nb _ _ (gb hL (by nlinarith) (b1.mono' k1) (b2.mono' k1) (sml (hCd φ B hφ hf (rightDerivativesBounded_mono hB (le_max_right _ _)))
      (norm_le_of_seminormBound hB') k0.cast_nonneg le_rfl) (by simp [hz]; nlinarith) (by simp [hz]; nlinarith))).trans ?_
    rw [show ∀ a b : ℝ, a * b * B * B' * A = a * (b * (B * B' * A)) by intros; ring]
    refine mul_le_mul_of_nonneg_left ?_ m0
    have t1 : 0 ≤ 2 * cT K (Fin n) k0 * L ^ (k0 : ℝ) := by positivity
    have : 0 ≤ B * B' * A := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self Cd) (mul_nonneg t1 this)]
  · rw [mul_assoc _ B, mul_assoc (_ * _) (_ + 1)]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity))) m0
  · have := main hD hc fin hP Fc Fi hz ha Fb hΦ hs
    exact ⟨this.1, this.2.trans (key s)⟩
  · have := (main hD hc fin hP (F := fun g => F (iT g)) (Fc.comp continuous_adelicInvTranspose) (fun γ g => by simp only [adelicInvTranspose_mul, iT_ratG, Fi])
      (z := -z) (s := 1 - s) (by simp [hz]) (fun τ g => by
        simp only [adelicInvTranspose_mul, iT_scA_eq_scA_inv, ← aI_neg_eq_inv]; rw [show F _ = _ from ha _ _]; simp [F])
      (fun r r0 => (Fb r r0).imp fun _ h => h.ti) hΦ.ft (by simp; linarith)).2
    refine this.trans (Eq.trans ?_ (key s))
    rw [← integral_comp_invTranspose μ₁ hD₁ (fun g => F g * E0c Φ (nd K (Fin n) * s + z) g) fun γ g => by simp only [Fi, thetaMellinContinuation_rationalGL_mul]]
    congr 1; refine integral_congr_ae (.of_forall fun g => ?_)
    beta_reduce
    rw [thetaMellinContinuation_functional_equation hΦ.inv, adelicInvTranspose_adelicInvTranspose, absDet_adelicInvTranspose, show ad g.1 = 1 from mem_normOneSubgroup.1 g.2]
    congr 1; simp only [inv_one, Complex.ofReal_one, one_mul]; congr 1; ring
theorem wt_cont {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) (k : ℝ) : Continuous (wt N k : AdelicRowVector K ι → ℝ) := by
  have : IsClopen {x : AdelicRowVector K ι | Lev N x} := ⟨by
    simp only [Lev, Set.ofPred_forall]
    exact isClosed_iInter fun i => isCompact_integralFiniteAdeles₄.isClosed.preimage (by fun_prop), lev_open N⟩
  exact Continuous.if (fun a ha => by simp [this.frontier_eq] at ha)
    ((continuous_const.add inf_cont.norm).rpow_const fun x => .inl (show 1 + ‖inf x‖ ≠ 0 by positivity)) continuous_const
omit [NeZero n] in
theorem jl (hd : Decay) : EqualRankIntegral.EqualRankIntegrandBound := by
  intro K _ _ n μ DP U L x y hn hμ hP hU hL hx
  have : NeZero n := ⟨hn.ne'⟩
  let μ₁ : Measure (G1 K (Fin n)) := Measure.haar
  obtain ⟨D₁, -, hD₁⟩ := L2.exists_fd (Γ1 K (Fin n))
  obtain ⟨c, c0, hc⟩ := split μ μ₁
  obtain ⟨hD, hc⟩ := hc D₁ (hD₁ μ₁)
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ₁ D₁ inferInstance (hD₁ μ₁)).1
  have n0 := archimedeanDimension_pos (K := K) (ι := Fin n)
  have p : 0 < nd K (Fin n) * (x - 1) / 2 := by have := sub_pos.2 hx; positivity
  set ε := nd K (Fin n) * (x - 1) / 2 with hε
  obtain ⟨k0, hk0⟩ := exists_nat_ge (nd K (Fin n) * |y| + ε + (nd K (Fin n) + ε))
  obtain ⟨kd, Cd, hCd⟩ := hd K n U k0 hn hU
  set T := cT K (Fin n) (nd K (Fin n) + ε) * L ^ (nd K (Fin n) + ε) + cT K (Fin n) k0 * L ^ (k0 : ℝ) with hT
  refine ⟨max k0 kd, c * μ₁.real D₁ * (|T| * |Cd| * ∫ τ : ℝ, Real.exp (-ε * |τ|)),
    fun φ φ' B B' Φ A z hφ hf hB hφ' hB' b1 hz ha σ h1 h2 => ?_⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (norm_le_of_seminormBound hB 1)
  have B0' : 0 ≤ B' := (norm_nonneg _).trans (norm_le_of_seminormBound hB' 1)
  have A0 := b1.nonneg
  have a := abs_nonneg y; have a1 := le_abs_self y
  have b1 := b1.mono' (Nat.cast_le.2 (le_max_left k0 kd))
  have b : Bd L k0 A fun x : AdelicRowVector K (Fin n) => ((A * wt L k0 x : ℝ) : ℂ) := bd_of A0 fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg A0 (wt_nonneg _ _ _))]
  have sm := fun r => sml (r := r) (hCd φ B hφ hf (rightDerivativesBounded_mono hB (le_max_right _ _))) (norm_le_of_seminormBound hB')
  have := (unfold hD hc fin hP (hφ.cont.mul hφ'.cont) (fun γ g => by simp only [Pi.mul_apply, hφ.inv, hφ'.inv]) hz ha
    (Complex.continuous_ofReal.comp (continuous_const.mul (wt_cont L k0))) hL b (s := σ) (by nlinarith) ((exp_abs_int p).const_mul _)
    (theta_sum_le_exp_decay hL b (lt_add_of_pos_right _ p) p (by simp; nlinarith) (by simp; nlinarith) (sm _ (by linarith) (by nlinarith))
      (sm _ k0.cast_nonneg le_rfl))).1
  refine (lintegral_mono fun g => ?_).trans (this.trans (le_of_eq (congrArg _ ?_)))
  · show _ ≤ ‖φ g * φ' g * (((A * wt L k0 (lr g) : ℝ) : ℂ) * (ad g : ℂ) ^ (σ : ℂ))‖ₑ
    rw [enorm_mul (φ g * φ' g), enorm_mul (_ : ℂ) (_ ^ _), mul_assoc, ← ofReal_norm ((ad g : ℂ) ^ _),
      Complex.norm_cpow_eq_rpow_re_of_pos (ad_pos g), Complex.ofReal_re, ← ofReal_norm (Φ _), ← ofReal_norm ((_ : ℝ) : ℂ)]
    exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal ((b1.le _).trans (by
      rw [Complex.norm_real]; exact le_abs_self _))) _) _
  · simp only [norm_mul, integral_const_mul, Real.norm_eq_abs, Real.abs_exp, abs_of_nonneg A0, abs_of_nonneg B0,
      abs_of_nonneg B0', ← hT]
    ring
end RankinSelbergTheory.D
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Pointwise FourierTransform InnerProductSpace
noncomputable section
namespace RankinSelbergTheory.D
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Nonempty ι] {N N' : ℕ} {k C C' : ℝ} {Φ : AdelicRowVector K ι → ℂ} {ω : Hecke K} {s : ℂ}
instance : IsProbabilityMeasure ((ν1 K).restrict (D1 K)) := q1.prob
theorem continuous_Ep_of_rapidDecay (h : Rap Φ) (w : ℂ) : Continuous (Ep Φ w) := by
  obtain ⟨hc, N, hN, h⟩ := h
  obtain ⟨C, hC⟩ := h (max (nd K ι) w.re + 1)
  exact continuous_thetaMellinPositivePart (.const hc hC hN) ((le_max_left _ _).trans_lt (lt_add_one _)) continuous_id continuous_const
    fun _ => (le_max_right _ _).trans_lt (lt_add_one _)
theorem normOneProjection_splitCentre_mul (τ : ℝ) (g : GA K ι) : pj (scA (aI τ) * g) = pj g := Subtype.ext (by
  show scA (aI (-tG _)) * _ = scA _ * _
  rw [logNormDet_mul, tG_scA_aI, a_mul]; congr 3; ring)
end RankinSelbergTheory.D
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Pointwise FourierTransform InnerProductSpace
noncomputable section
namespace RankinSelbergTheory.D
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def lg (t : IdeleGroup₃ K) : ℝ := Real.log (abI t) / dK K
theorem continuous_ideleLog : Continuous (lg : IdeleGroup₃ K → ℝ) := (continuous_ideleNorm₃.log fun _ => (ideleNorm_pos₂ _).ne').div_const _
theorem ideleLog_mul₃ (a b : IdeleGroup₃ K) : lg (a * b) = lg a + lg b := by
  rw [lg, ideleNorm_mul₃, Real.log_mul (ideleNorm_pos₂ _).ne' (ideleNorm_pos₂ _).ne', add_div]; rfl
theorem lg_eq_zero_of_I1 (c : I1 K) : lg c.1 = 0 := by rw [lg, show abI c.1 = 1 from c.2]; simp
theorem ideleLog_splitCentre (τ : ℝ) : lg (aI τ : IdeleGroup₃ K) = τ := by
  rw [lg, ideleNorm_archimedeanScalar, Real.log_exp, mul_div_cancel_left₀ _ (by exact_mod_cast dK_pos.ne')]
def p1 (t : IdeleGroup₃ K) : I1 K := ⟨aI (-lg t) * t, by
  show abI _ = 1
  have d : (dK K : ℝ) ≠ 0 := by exact_mod_cast dK_pos.ne'
  rw [ideleNorm_mul₃, ideleNorm_archimedeanScalar, lg, mul_neg, mul_div_cancel₀ _ d, Real.exp_neg, Real.exp_log (ideleNorm_pos₂ t), inv_mul_cancel₀ (ideleNorm_pos₂ t).ne']⟩
theorem p1_cont : Continuous (p1 : IdeleGroup₃ K → _) := ((continuous_archimedeanScalarIdele.comp continuous_ideleLog.neg).mul continuous_id).subtype_mk _
def spI : I1 K × ℝ ≃ₜ IdeleGroup₃ K where
  toFun p := aI p.2 * p.1.1
  invFun t := (p1 t, lg t)
  left_inv p := by
    have : lg (aI p.2 * p.1.1) = p.2 := by rw [ideleLog_mul₃, ideleLog_splitCentre, lg_eq_zero_of_I1, add_zero]
    refine Prod.ext (Subtype.ext ?_) this
    show aI (-lg _) * _ = _
    rw [this, aI_neg_eq_inv, inv_mul_cancel_left]
  right_inv t := by show aI _ * (aI (-lg t) * t) = t; rw [aI_neg_eq_inv, mul_inv_cancel_left]
  continuous_toFun := (continuous_archimedeanScalarIdele.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)
  continuous_invFun := p1_cont.prodMk continuous_ideleLog
instance : (ν1 K).IsHaarMeasure := q1.1
theorem νA_eq : νA K = ((ν1 K).prod volume).map spI := by
  rw [← Measure.prod_swap, Measure.map_map spI.measurable measurable_swap]; rfl
instance : (νA K).IsHaarMeasure := νA_eq (K := K) ▸ haar_split (ν1 K) spI fun p q => by
  show aI (p.2 + q.2) * (p.1.1 * q.1.1) = aI _ * _ * (aI _ * _)
  rw [archimedeanScalarIdele_add, mul_mul_mul_comm]
variable [Nonempty ι] {Φ : AdelicRowVector K ι → ℂ} {ω : Hecke K} {s : ℂ}
end RankinSelbergTheory.D
end
end
