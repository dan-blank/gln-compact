import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticHypotheses
import Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.WhittakerContinuity
import Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.HeightIntegrability
import Functoriality.SmallRank.LFunctions.Unfolding.GlobalUnfolding
import Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.GodementConvergence
import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.Main
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
import Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
theorem ht_nonneg (g : GA F S0 n) : 0 ≤ htA g := by
  unfold htA
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => mnorm_nonneg' _)
    (Finset.prod_nonneg fun _ _ => mnorm_nonneg' _)) (finprod_nonneg fun _ => mnorm_nonneg' _)
theorem bddBelow_range_one_add_height (g : GA F S0 n) : BddBelow (Set.range fun γ : Sp n F => 1 + htA (ιG S0 γ * g)) :=
  ⟨1, by rintro _ ⟨γ, rfl⟩; simpa using ht_nonneg _⟩
theorem one_le_quotientNormSp (g : GA F S0 n) : 1 ≤ quotientNormSp g := le_ciInf fun γ => by simpa using ht_nonneg _
theorem quotientNormSp_le_one_add_height_mul (γ) (g : GA F S0 n) : quotientNormSp g ≤ 1 + htA (ιG S0 γ * g) := ciInf_le (bddBelow_range_one_add_height g) γ
theorem quotientNormSp_le_one_add_height (g : GA F S0 n) : quotientNormSp g ≤ 1 + htA g := by simpa using quotientNormSp_le_one_add_height_mul 1 g
theorem quotientNormSp_rational_mul (γ) (g : GA F S0 n) : quotientNormSp (ιG S0 γ * g) = quotientNormSp g := by
  unfold quotientNormSp
  rw [← (Equiv.mulRight γ).surjective.iInf_comp fun γ' => 1 + htA (ιG S0 γ' * g)]
  simp [ιG_mul, mul_assoc]
theorem measurable_quotientNormSp [NeZero n] : Measurable (quotientNormSp : GA F S0 n → ℝ) :=
  Measurable.iInf fun γ => (continuous_const.add (htA_cont.comp (continuous_const_mul _))).measurable
theorem W_G {du w} (h : w ∈ 𝒲 ρ f du) : w ∈ 𝒢 f := ⟨h.1.1, h.2⟩
theorem genuine_mul_heightFunction {b : ℝ → ℂ} (hb : Continuous b) {φ : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M φ) :
    GenFn C M fun x => b (Real.log (AdelicIwasawaHeight (prH C M x))) * φ x := by
  obtain ⟨a1, a2, J0, J, a3, a4, a5, a6⟩ := h
  refine ⟨fun z e x hz => by dsimp only; rw [a1 z e x hz, metaplecticProjection_mul, hz.1, one_mul, mul_left_comm], fun x =>
    (hb.comp ((continuous_adelicHeight.comp (continuous_metaplecticProjection_mul_real x)).log fun _ => (adelicHeight_pos _).ne')).mul (a2 x),
    fun v => J0 v ⊓ (Kv n v.1).subgroupOf _, fun v => J v ⊓ (Kv n v.1).subgroupOf _,
    fun v => (a3 v).inter (isOpen_Kv.preimage continuous_subtype_val),
    fun v => (a4 v).inter (isOpen_Kv.preimage continuous_subtype_val),
    (a5.and (GlobalWeilRepresentation.ae_good ψ)).mono fun v e => ?_, fun k p q r => funext fun x => ?_⟩
  · dsimp only; rw [e.1, top_inf_eq, Subgroup.subgroupOf_eq_top, ((M v).good e.2).1]
  have hk : prH C M k ∈ AdelicMaximalCompactSp S0 n := by
    refine ⟨fun w => ?_, fun v => ?_, mem_Kf.2 fun v => ?_⟩
    · rw [← proj_real_component_eq, p]; simp
    · obtain ⟨j, a, b⟩ := q v
      rw [← pr_fin_eq_prH_component, b, Mp.projSection]; exact a.2
    · obtain ⟨j, a, b⟩ := r v
      rw [← proj_finite_component_eq, b, Mp.projSection]; exact a.2
  have := congrFun (a6 k p (fun v => let ⟨j, a, b⟩ := q v; ⟨j, a.1, b⟩) fun v => let ⟨j, a, b⟩ := r v; ⟨j, a.1, b⟩) x
  show b _ * φ (x * k) = _
  rw [metaplecticProjection_mul, adelicHeight_mul_of_mem_KA _ hk, show φ (x * k) = φ x from this]
theorem mul_heightFunction_mem_ambientSpace {b : ℝ → ℂ} (hb : Continuous b) {φ : AdelicMetaplecticGroup C M → ℂ} (h : φ ∈ 𝒢 f) :
    (fun x => b (Real.log (AdelicIwasawaHeight (prH C M x))) * φ x) ∈ 𝒢 f := by
  refine ⟨genuine_mul_heightFunction hb h.1, fun x => ?_⟩
  convert Submodule.smul_mem _ (b (Real.log (AdelicIwasawaHeight (prH C M x)))) (h.2 x) using 1
  funext k
  simp only [onK, metaplecticProjection_mul, adelicHeight_mul_of_mem_KA _ k.2, Pi.smul_apply, smul_eq_mul]
theorem C_norm (hε : IsEps C M ε) {φ} (h : φ ∈ 𝒞 ε f) (γ) {x y : AdelicMetaplecticGroup C M}
    (e : prH C M y = ιG S0 γ * prH C M x) : ‖φ y‖ = ‖φ x‖ := by
  rw [(E4.GenFn.gen h.1.1).norm_eq (y := liftH C M (ιG S0 γ) * x) (by rw [e, metaplecticProjection_mul, metaplecticProjection_lift]),
    h.2 _ _ (GlobalIntertwining.lift_Γ _), norm_mul, GlobalIntertwining.eps_norm hε (GlobalIntertwining.lift_Γ _), one_mul]
theorem C_inj (hε : IsEps C M ε) {σ : GA F S0 n → AdelicMetaplecticGroup C M} (hσ : IsSect σ) {φ} (h : φ ∈ 𝒞 ε f)
    (h0 : (fun y => φ (σ y)) =ᵐ[m.μ.restrict m.D] 0) : φ = 0 := by
  have := m.haar
  have hc := E4.norm_cont h.1.1
  have hg := E4.GenFn.gen h.1.1
  have h1 : ∫⁻ g, ‖φ (liftH C M g)‖ₑ ∂m.μ = 0 := by
    rw [IsFundamentalDomain.lintegral_eq_tsum'' m.fd]
    refine ENNReal.tsum_eq_zero.2 fun γ => (lintegral_congr_ae (h0.mono fun y hy => ?_)).trans lintegral_zero
    obtain ⟨γ', e⟩ := mem_ΓG.1 γ.2
    have : ‖φ (liftH C M (γ.1 * y))‖ = ‖φ (σ y)‖ := C_norm hε h γ' (by rw [metaplecticProjection_lift, hσ.1, e])
    rw [show φ (σ y) = 0 from hy, norm_zero, norm_eq_zero] at this
    show ‖φ (liftH C M (γ.1 * y))‖ₑ = 0
    rw [this, enorm_zero]
  have h2 : (fun g => ‖φ (liftH C M g)‖) = 0 := by
    refine (hc.ae_eq_iff_eq m.μ continuous_zero).1 ?_
    simp only [← ofReal_norm] at h1
    filter_upwards [(lintegral_eq_zero_iff hc.measurable.ennreal_ofReal).1 h1] with g hg
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 hg) (norm_nonneg _)
  funext x
  exact norm_eq_zero.1 ((hg.norm_eq (metaplecticProjection_lift _).symm).trans (congrFun h2 _))
theorem lev_spec {j} (hj : j ≤ n) {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j)) :
    lev u ∈ LeviUnipotentRadical F S0 n ∧ (mA (lev u))⁻¹ * u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n) := by
  obtain ⟨h1, h2, h3⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hu
  obtain ⟨a, ha, v, hv, e⟩ := E6.exists_borelRadical_decomposition (mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun w => maximalParabolicRadical_le_borelRadical j hj (h1 w),
    fun w => maximalParabolicRadical_le_borelRadical j hj (h2 w), maximalParabolicRadical_le_borelRadical j hj h3⟩)
  exact Classical.epsilon_spec (p := fun a => a ∈ LeviUnipotentRadical F S0 n ∧ (mA a)⁻¹ * u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n))
    ⟨a, ha, by rwa [e, inv_mul_cancel_left]⟩
theorem prH_uH_eq_of_mem_radA {j} (hj : j ≤ n) {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j)) : prH C M (uH C M u) = u := by
  rw [uH, metaplecticProjection_mul, metaplecticProjection_leviLift, metaplecticProjection_unipotentLift (lev_spec hj hu).2, mul_inv_cancel_left]
theorem prH_zH_eq_mA_zA (t) : prH C M (splitCentreElement C M t) =
    mA (E2.zA S0 n (t / (Fintype.card (InfinitePlace F) * Fintype.card (Fin n)))) := by
  rw [splitCentreElement, metaplecticProjection_mul, metaplecticProjection_inv, metaplecticProjection_leviLift, metaplecticProjection_leviLift, adelicSiegelLevi_one, inv_one, mul_one]
theorem HA_mA_mul_eq_abDet_mul (a) (g : GA F S0 n) : AdelicIwasawaHeight (mA a * g) = abDet a * AdelicIwasawaHeight g := by simpa using adelicHeight_siegelParabolic_mul a (one_mem _) g
theorem abDet_z [NeZero n] (t : ℝ) : abDet (E2.zA (F := F) S0 n
    (t / (Fintype.card (InfinitePlace F) * Fintype.card (Fin n)))) = Real.exp t := by
  have : (0 : ℝ) < Fintype.card (InfinitePlace F) * Fintype.card (Fin n) := by positivity
  rw [E2.absDet_splitCenter, mul_div_cancel₀ _ this.ne']
theorem basic (hε : IsEps C M ε) (hm : InMeas m) (S : Setup C M)
    (h1 : ∀ φ r, (∀ δ > (0 : ℝ), ∃ φ' ∈ (dataOf m l ε ρ f S).𝒞, (dataOf m l ε ρ f S).Bd r δ (φ - φ')) →
      φ ∈ (dataOf m l ε ρ f S).𝒞)
    (h2 : ∀ j, ∀ φ ∈ (dataOf m l ε ρ f S).𝒞, ∀ x, Integrable (fun u => (dataOf m l ε ρ f S).cf j u *
      φ ((dataOf m l ε ρ f S).nn j u x)) ((dataOf m l ε ρ f S).ν j))
    (h3 : ∀ j, ∀ φ ∈ (dataOf m l ε ρ f S).𝒞, (dataOf m l ε ρ f S).constantTerm₂ j φ ∈ (dataOf m l ε ρ f S).𝒢) :
    (dataOf m l ε ρ f S).Basic := by
  have : NeZero n := ⟨by have := S.hn; omega⟩
  refine ⟨fun x => one_le_quotientNormSp _, by show (0 : ℝ) ≤ _ / 2; positivity, isFiniteMeasure_restrict.2 hm.2.2.1.ne,
    fun φ h => (S.hσ.2 φ h.1.1).aestronglyMeasurable, ?_, fun φ h => C_inj hε S.hσ h, fun φ h => h.1,
    sup_le (fun _ => W_G) fun _ => W_G, h1, fun b hb φ h => mul_heightFunction_mem_ambientSpace hb h, fun j => (S.q j).prob,
    fun j u => ?_, h2, fun j x => ?_, h3, fun γ => (GlobalIntertwining.eps_norm hε (GlobalIntertwining.lift_Γ _)).le, fun t x => ?_, fun a x => ?_⟩
  · show AEMeasurable (fun y => quotientNormSp (prH C M (S.σ y))) _
    simp only [S.hσ.1]; exact measurable_quotientNormSp.aemeasurable
  · show ‖(γH C M _)⁻¹‖ ≤ 1
    rw [norm_inv, γH_norm, inv_one]
  · obtain ⟨K, hK, h'⟩ := (S.q j).2.2.2
    have h := (ae_restrict_mem₀ (S.q j).2.1.nullMeasurableSet).mono h'
    obtain ⟨B, hB⟩ := htA_bdd (hK.image (continuous_subtype_val.mul (continuous_const (y := prH C M x))))
    refine ⟨1 + B, h.mono fun u hu => (quotientNormSp_le_one_add_height _).trans ?_⟩
    show 1 + htA (prH C M (uH C M u.1 * x)) ≤ _
    rw [metaplecticProjection_mul, prH_uH_eq_of_mem_radA j.2.2 u.2]
    exact add_le_add_right (hB _ ⟨u, hu, rfl⟩) 1
  · show Real.log (AdelicIwasawaHeight (prH C M (splitCentreElement C M t * x))) = t + Real.log _
    rw [metaplecticProjection_mul, prH_zH_eq_mA_zA, HA_mA_mul_eq_abDet_mul, abDet_z, Real.log_mul (Real.exp_ne_zero _) (adelicHeight_pos _).ne', Real.log_exp]
  · show Real.log (AdelicIwasawaHeight (prH C M (mH C M a.1 * x))) = Real.log _
    rw [metaplecticProjection_mul, metaplecticProjection_leviLift, HA_mA_mul_eq_abDet_mul, mem_normOneAdelicGL_iff.1 a.2, one_mul]
end EisensteinContinuation.C
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
theorem γH_z (t : ℝ) : γH C M (E2.zA S0 n t) = γH C M 1 := by
  have : (E2.zA (F := F) S0 n t).1.val.det = ((fun _ => Real.exp t ^ n, 1) : RR F S0) := by
    show (Matrix.scalar (Fin n) (HeckeIntegralRelation.eR F S0 t).val).det = _
    rw [Matrix.scalar_apply, det_diagonal]; ext <;> simp [HeckeIntegralRelation.eR]
  unfold γH
  rw [this]
  congr 2
  · exact Finset.prod_congr rfl fun w _ => by
      exact ((C.re w).γψ_pos _ (show 0 < Real.exp t ^ n by positivity)).trans ((C.re w).γψ_pos _ (by simp)).symm
  · exact Finset.prod_congr rfl fun w _ => by simp [evS]
theorem siegel (hε : IsEps C M ε) (S : Setup C M) (h1 : ∀ g, ∃ γ j a, InSiegelSetWithMaxRoot S.Ω S.t (ιG S0 γ * g) j a)
    (h2 : ∃ c, ∀ g j a, InSiegelSetWithMaxRoot S.Ω S.t g j a → -c ≤ Real.log (AdelicIwasawaHeight g))
    (h3 : ∃ B c : ℝ, 0 < c ∧ ∀ g j a, InSiegelSetWithMaxRoot S.Ω S.t g j a → 1 + htA g ≤ B * a ^ c)
    (h4 : ∀ T, ∃ a₀, ∀ g a, InSiegelSetWithMaxRoot S.Ω S.t g ⟨n, S.hn, le_rfl⟩ a → a₀ < a → T < Real.log (AdelicIwasawaHeight g)) :
    (dataOf m l ε ρ f S).Siegel := by
  refine ⟨fun x => ?_, ⟨S.t, S.ht, fun y j a ⟨_, _, _, _, _, _, _, _, _, h⟩ => (h j).1.trans (h j).2⟩,
    h2.imp fun c h y => h _, h3.imp fun B => .imp fun c h => ⟨h.1, fun y j a e => (quotientNormSp_le_one_add_height _).trans (h.2 _ j a e)⟩,
    fun T => (h4 T).imp fun a h y => h _⟩
  obtain ⟨γ, j, a, h⟩ := h1 (prH C M x)
  refine ⟨liftH C M (ιG S0 γ * prH C M x), j, a, ?_, ?_, fun φ hφ => C_norm hε hφ γ (metaplecticProjection_lift _)⟩
  · show InSiegelSetWithMaxRoot _ _ (prH C M _) _ _
    rwa [metaplecticProjection_lift]
  · show quotientNormSp (prH C M _) = _
    rw [metaplecticProjection_lift, quotientNormSp_rational_mul]; rfl
theorem metaplecticLeviRestriction_add (a b : AdelicMetaplecticGroup C M → ℂ) (x) : metaplecticLeviRestriction (a + b) x = metaplecticLeviRestriction a x + metaplecticLeviRestriction b x :=
  funext fun _ => by simp [metaplecticLeviRestriction, mul_add]
theorem metaplecticLeviRestriction_smul (c : ℂ) (a : AdelicMetaplecticGroup C M → ℂ) (x) : metaplecticLeviRestriction (c • a) x = c • metaplecticLeviRestriction a x :=
  funext fun _ => by simp [metaplecticLeviRestriction, mul_left_comm]
theorem C2_smul {c : NormOneAdelicGL F S0 n → ℂ} (h : c ∈ C2L l) (a : ℂ) : a • c ∈ C2L l :=
  ⟨h.1.const_smul a, fun γ hγ g => by simp [h.2.1 γ hγ g], h.2.2.1.const_smul a, fun U hU ν E hq g => by
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, h.2.2.2 U hU ν E hq g, mul_zero]⟩
theorem Rapid.smul {c : NormOneAdelicGL F S0 n → ℂ} (h : Rapid c) (a : ℂ) : Rapid (a • c) := fun r =>
  let ⟨B, hB⟩ := h r
  ⟨‖a‖ * B, fun x => by rw [Pi.smul_apply, norm_smul, mul_assoc]; gcongr; exact hB x⟩
theorem sec_res {du w} (h : Sec C M ρ du w) (x) : ∃ φ ∈ ρ, metaplecticLeviRestriction w x =
    fun a => ex φ (if du then (starGL a.1.1, starGL a.1.2) else a.1) := by
  obtain ⟨φ, hφ, e⟩ := h.2.2.2 x
  exact ⟨φ, hφ, funext fun a => by
    rw [metaplecticLeviRestriction, e, mem_normOneAdelicGL_iff.1 a.2, Real.one_rpow, Complex.ofReal_one, mul_one, inv_mul_cancel_left₀ (γH_ne _)]⟩
theorem res_Psi (w : AdelicMetaplecticGroup C M → ℂ) (x) : metaplecticLeviRestriction w x = fun a => E4.Psi w x a.1 := funext fun a => by
  simp [metaplecticLeviRestriction, E4.Psi, E4.ad, mem_normOneAdelicGL_iff.1 a.2]
theorem W_D [NeZero n] (hn : 1 ≤ n) (hr : CuspFormsRapidDecay l) (hρ : l.Cusp ρ) {du w} (h : w ∈ 𝒲 ρ f du) : w ∈ 𝒟 l f := by
  obtain ⟨ρ', h1, h2⟩ := E6.sec_false hn hρ h.1
  refine Submodule.subset_span ⟨W_G h, h2.2.2.1, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨φ, hφ, e⟩ := sec_res h2 x
    simp only [Bool.false_eq_true, if_false, E2.ex_coe] at e
    exact e ▸ h1.1.1 hφ
  · obtain ⟨a, u, hu, k, hk, rfl⟩ := cover_iwasawa_decomposition x
    obtain ⟨φ, hφ, e⟩ := E6.sec_Psi h2 k
    have hg := E4.GenFn.gen h2.1
    rw [res_Psi, mul_assoc, E4.Psi_leviLift_mul hg h2.2.2.1, E4.Psi_unipotentLift_mul hg h2.2.2.1 hu, e, ← E2.extend_rightTranslate_normOneProjection]
    have := (hr ρ' h1 φ hφ (e ▸ E4.kFinite_Psi_of_mem_maximalCompact h2 hk) (pj a)).smul (γH C M a * E4.ad (E4.rh n) a)
    convert this using 2 with t
    simp [E2.ex_coe]
end EisensteinContinuation.C
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
theorem exists_θ (hn : 1 ≤ n) (t : AdelicMetaplecticGroup C M) : ∃ θ : AdelicMetaplecticGroup C M → ℂ, GenFn C M θ ∧ θ t = 1 ∧
    (∀ a x, θ (mH C M a * x) = (γH C M a)⁻¹ * (abDet a ^ (1 / 2 : ℝ) : ℝ) * θ x) ∧
    ∀ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ∀ x, θ (nH C M u * x) = θ x := by
  obtain ⟨a, b, c, d⟩ := GlobalIntertwining.exists_Φ t
  have e : ∀ t, ωH C M a b t 0 = ωA C M a b t 0 0 := fun t => by simp [ωH_eq, ← Pi.zero_def]
  refine ⟨fun x => ωH C M a b x 0, (stTheta hn a b c).2.1 0, (e _).trans d, fun g x => ?_, fun u hu x => ?_⟩
  · simp only [e, ωA_m c, zero_vecMul]
  · simp only [e, GlobalIntertwining.ωA_n0 c hu]
theorem conj_lev {v : Pl F} {χ} (N : Mp n v χ) (y : N.G) {J : Subgroup N.K'} (hJ : IsOpen (J : Set N.K')) :
    ∃ J' : Subgroup N.K', IsOpen (J' : Set N.K') ∧ (∀ k ∈ J', ∃ j ∈ J, N.s k * y = y * N.s j) ∧
      (J = ⊤ → (∃ κ, y = N.s κ) → J' = ⊤) := by
  let J' : Subgroup N.K' := {
    carrier := {k | ∃ j ∈ J, N.s k * y = y * N.s j}
    one_mem' := ⟨1, one_mem _, by simp⟩
    mul_mem' := fun ⟨j, a, b⟩ ⟨j', a', b'⟩ => ⟨j * j', mul_mem a a', by
      rw [map_mul, map_mul, mul_assoc, b', ← mul_assoc, b, mul_assoc]⟩
    inv_mem' := fun {k} ⟨j, a, b⟩ => ⟨j⁻¹, inv_mem a, by
      rw [map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, b, mul_inv_cancel_right]⟩ }
  refine ⟨J', J'.isOpen_of_mem_nhds (g := 1) ?_, fun k h => h, ?_⟩
  · filter_upwards [LA.ev_conj N y⁻¹ (p := (· ∈ J)) (hJ.mem_nhds (one_mem _))] with k ⟨j, a, b⟩
    exact ⟨j, a, by rw [inv_mul_eq_iff_eq_mul] at b; rw [b]; group⟩
  · rintro rfl ⟨κ, rfl⟩
    exact eq_top_iff.2 fun k _ => ⟨κ⁻¹ * k * κ, trivial, by simp [mul_assoc]⟩
theorem genuine_rightTranslation {φ : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M φ) (y) : GenFn C M (rt y φ) := by
  obtain ⟨a1, a2, J0, J, a3, a4, a5, a6⟩ := h
  choose J0' b1 b2 b3 using fun v => conj_lev (C.fin v) (y.1.2 v) (a3 v)
  choose J' c1 c2 c3 using fun v => conj_lev (M v) (y.2.1.2 v) (a4 v)
  refine ⟨fun z e x hz => by simp only [rt, mul_assoc, a1 z e _ hz], fun x => ?_, J0', J', b1, c1,
    (a5.and (E4.Ghf_ae y.2)).mono fun v e => c3 v e.1 e.2, fun k p q r => funext fun x => ?_⟩
  · refine ((a2 (x * y)).comp (f := fun t => y.1.1⁻¹ * t * y.1.1) (by fun_prop)).congr fun t => congrArg φ ?_
    exact Prod.ext (Prod.ext (by simp [mul_assoc]) (by simp)) (by simp)
  · have := congrFun (a6 (y⁻¹ * k * y) (by simp [p]) (fun v => ?_) fun v => ?_) (x * y)
    · simpa [rt, mul_assoc] using this
    · obtain ⟨j, a, b⟩ := q v
      obtain ⟨j', a', b'⟩ := b2 v j a
      exact ⟨j', a', show (y.1.2 v)⁻¹ * k.1.2 v * y.1.2 v = _ by rw [mul_assoc, b, b', inv_mul_cancel_left]⟩
    · obtain ⟨j, a, b⟩ := r v
      obtain ⟨j', a', b'⟩ := c2 v j a
      exact ⟨j', a', show (y.2.1.2 v)⁻¹ * k.2.1.2 v * y.2.1.2 v = _ by rw [mul_assoc, b, b', inv_mul_cancel_left]⟩
theorem T_fin (hf : GenFn C M f) [FiniteDimensional ℂ (E4.CompactTranslateSpan f)] : ∃ s : Set (AdelicMetaplecticGroup C M × AdelicMetaplecticGroup C M), s.Finite ∧
    𝒯 f ≤ Submodule.span ℂ ((fun p => onK (rt p.2 f) p.1) '' s) := by
  obtain ⟨k, t, c, B, -, hc⟩ := E4.translate_expansion_bounded hf (S := E4.CoverMaximalCompact C M) le_rfl
  refine ⟨(⋃ j, (c j).support) ×ˢ Set.range fun j => (t j).1,
    (Set.finite_iUnion fun j => Finset.finite_toSet _).prod (Set.finite_range _), Submodule.span_le.2 ?_⟩
  rintro _ ⟨⟨x, k2⟩, rfl⟩
  have : onK (rt k2.1 f) x = ∑ i, ((c i).sum fun x a => a * f (x * k2.1)) •
      ∑ j, f (x * (t j).1) • ∑ y ∈ (c j).support, c j y • onK (rt (t i).1 f) y := funext fun k => by
    have e1 := congrFun (hc _ k2.2).1 (x * k.1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e1 ⊢
    refine e1.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
    have e2 := congrFun (hc (k.1 * (t i).1) (by
      show prH C M _ ∈ AdelicMaximalCompactSp S0 n; rw [metaplecticProjection_mul]; exact mul_mem_KA k.2 (t i).2)).1 x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rt, Finsupp.sum, ← mul_assoc] at e2
    simp only [rt, onK, e2, mul_comm (f (x * _))]
  dsimp only
  rw [this]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (sum_mem fun j _ => Submodule.smul_mem _ _ (sum_mem fun y hy =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(y, (t i).1), ⟨Set.mem_iUnion.2 ⟨j, hy⟩, i, rfl⟩, rfl⟩)))
theorem T_fd {du} (hf : Sec C M ρ du f) : FiniteDimensional ℂ (𝒯 f) := by
  have := hf.2.1
  obtain ⟨s, hs, h⟩ := T_fin hf.1
  have := FiniteDimensional.span_of_finite ℂ (hs.image fun p => onK (rt p.2 f) p.1)
  exact Submodule.finiteDimensional_of_le h
def Lev (J0 : ∀ v : S0, Subgroup (C.fin v).K') (J : ∀ v, Subgroup (M v).K') (k : AdelicMetaplecticGroup C M) : Prop :=
  k.1.1 = 1 ∧ (∀ v, ∃ j ∈ J0 v, k.1.2 v = (C.fin v).s j) ∧ ∀ v, ∃ j ∈ J v, k.2.1.2 v = (M v).s j
def Ok (J0 : ∀ v : S0, Subgroup (C.fin v).K') (J : ∀ v, Subgroup (M v).K') : Prop :=
  (∀ v, IsOpen (J0 v : Set (C.fin v).K')) ∧ (∀ v, IsOpen (J v : Set (M v).K')) ∧ ∀ᶠ v in cofinite, J v = ⊤
theorem lev_K : ∃ J0 J, Ok (C := C) (M := M) J0 J ∧ ∀ k, Lev J0 J k → prH C M k ∈ AdelicMaximalCompactSp S0 n := by
  refine ⟨fun v => (Kv n v.1).subgroupOf _, fun v => (Kv n v.1).subgroupOf _,
    ⟨fun v => isOpen_Kv.preimage continuous_subtype_val, fun v => isOpen_Kv.preimage continuous_subtype_val,
    (GlobalWeilRepresentation.ae_good ψ).mono fun v e => ?_⟩, fun k ⟨p, q, r⟩ => ⟨fun w => ?_, fun v => ?_, mem_Kf.2 fun v => ?_⟩⟩
  · dsimp only; rw [Subgroup.subgroupOf_eq_top, ((M v).good e).1]
  · rw [← proj_real_component_eq, p]; simp
  · obtain ⟨j, a, b⟩ := q v
    rw [← pr_fin_eq_prH_component, b, Mp.projSection]; exact a
  · obtain ⟨j, a, b⟩ := r v
    rw [← proj_finite_component_eq, b, Mp.projSection]; exact a
theorem lev_and {P Q : AdelicMetaplecticGroup C M → Prop} (h : ∃ J0 J, Ok J0 J ∧ ∀ k, Lev J0 J k → P k)
    (h' : ∃ J0 J, Ok J0 J ∧ ∀ k, Lev J0 J k → Q k) : ∃ J0 J, Ok J0 J ∧ ∀ k, Lev J0 J k → P k ∧ Q k := by
  obtain ⟨J0, J, ⟨a3, a4, a5⟩, a6⟩ := h
  obtain ⟨J0', J', ⟨b3, b4, b5⟩, b6⟩ := h'
  exact ⟨fun v => J0 v ⊓ J0' v, fun v => J v ⊓ J' v, ⟨fun v => (a3 v).inter (b3 v), fun v => (a4 v).inter (b4 v),
    (a5.and b5).mono fun v e => by simp [e.1, e.2]⟩, fun k ⟨p, q, r⟩ =>
    ⟨a6 k ⟨p, fun v => let ⟨j, a, b⟩ := q v; ⟨j, a.1, b⟩, fun v => let ⟨j, a, b⟩ := r v; ⟨j, a.1, b⟩⟩,
     b6 k ⟨p, fun v => let ⟨j, a, b⟩ := q v; ⟨j, a.2, b⟩, fun v => let ⟨j, a, b⟩ := r v; ⟨j, a.2, b⟩⟩⟩⟩
theorem lev_fin {ι : Type} {s : Set ι} (hs : s.Finite) {g : ι → AdelicMetaplecticGroup C M → ℂ} (h : ∀ i, GenFn C M (g i)) :
    ∃ J0 J, Ok J0 J ∧ ∀ k, Lev J0 J k → prH C M k ∈ AdelicMaximalCompactSp S0 n ∧ ∀ i ∈ s, rt k (g i) = g i := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using lev_K
  | @insert i s _ _ ih =>
    obtain ⟨J0, J, a3, a4, a5, a6⟩ := (h i).2.2
    obtain ⟨J0, J, a, b⟩ := lev_and ih ⟨J0, J, ⟨a3, a4, a5⟩, fun k e => a6 k e.1 e.2.1 e.2.2⟩
    exact ⟨J0, J, a, fun k e => ⟨(b k e).1.1, Set.forall_mem_insert.2 ⟨(b k e).2, (b k e).1.2⟩⟩⟩
theorem mem_G {du} (hf : Sec C M ρ du f) {φ : AdelicMetaplecticGroup C M → ℂ} (h1 : E4.Gen φ)
    (h2 : ∀ x : AdelicMetaplecticGroup C M, Continuous fun y => φ (x * ((y, 1), 1))) (h3 : IsFixedByIdempotent f φ) : φ ∈ 𝒢 f := by
  have := hf.2.1
  obtain ⟨s, hs, h⟩ := T_fin hf.1
  obtain ⟨J0, J, a, b⟩ := lev_fin hs (g := fun p => rt p.2 f) fun p => genuine_rightTranslation hf.1 _
  refine ⟨⟨h1.isZ, h2, J0, J, a.1, a.2.1, a.2.2, fun k p q r => funext fun x => ?_⟩, h3⟩
  obtain ⟨c, d⟩ := b k ⟨p, q, r⟩
  have : ∀ κ ∈ Submodule.span ℂ ((fun p => onK (rt p.2 f) p.1) '' s),
      κ ⟨k, c⟩ = κ ⟨1, by rw [metaplecticProjection_one]; exact one_mem_KA⟩ := fun κ hκ => by
    refine Submodule.span_induction ?_ rfl (fun a b _ _ ha hb => by simp [ha, hb]) (fun c a _ ha => by simp [ha]) hκ
    rintro _ ⟨p, hp, rfl⟩
    simpa [onK, rt] using congrFun (d p hp) p.1
  simpa [onK, rt] using this _ (h (h3 x))
theorem exists_lagrange_interpolation_kType {du} (hf : Sec C M ρ du f) : ∃ (k : ℕ) (τ : Fin k → MetaplecticMaximalCompact C M → ℂ) (c : Fin k → MetaplecticMaximalCompact C M →₀ ℂ),
    (∀ j, τ j ∈ 𝒯 f) ∧ ∀ κ ∈ 𝒯 f, κ = ∑ j, ((c j).sum fun x a => a * κ x) • τ j := by
  have := T_fd hf
  obtain ⟨k, t, c, h⟩ := @E4.exists_lagrange_dual_expansion _ _ (fun p : AdelicMetaplecticGroup C M × MetaplecticMaximalCompact C M => onK (rt p.2.1 f) p.1) this
  exact ⟨k, _, c, fun j => Submodule.subset_span ⟨_, rfl⟩, h⟩
theorem T_int {du} (hf : Sec C M ρ du f) {U : Type} [MeasurableSpace U] {ν : Measure U} {g : U → MetaplecticMaximalCompact C M → ℂ}
    (h1 : ∀ u, g u ∈ 𝒯 f) (h2 : ∀ k, Integrable (fun u => g u k) ν) : (fun k => ∫ u, g u k ∂ν) ∈ 𝒯 f := by
  obtain ⟨k, τ, c, a, b⟩ := exists_lagrange_interpolation_kType hf
  have : (fun k => ∫ u, g u k ∂ν) = ∑ j, (∫ u, ∑ x ∈ (c j).support, c j x * g u x ∂ν) • τ j := funext fun k => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← integral_mul_const]
    rw [← integral_finsetSum _ fun j _ => (integrable_finsetSum _ fun x _ => (h2 x).const_mul _).mul_const _]
    refine integral_congr_ae (.of_forall fun u => (congrFun (b _ (h1 u)) k).trans ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.sum]
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (a j)
theorem levelThetaFixedPoints_fd {du} (hf : Sec C M ρ du f) {φ} (h : IsFixedByIdempotent f φ) : FiniteDimensional ℂ (E4.CompactTranslateSpan φ) := by
  obtain ⟨k, τ, c, a, b⟩ := exists_lagrange_interpolation_kType hf
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range
    fun j x => (c j).sum fun y a => a * onK φ x y)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range
    fun j x => (c j).sum fun y a => a * onK φ x y)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have : rt k φ = ∑ j, τ j ⟨k, hk⟩ • fun x => (c j).sum fun y a => a * onK φ x y := funext fun x => by
    refine (congrFun (b _ (h x)) ⟨k, hk⟩).trans ?_
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  dsimp only
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
end EisensteinContinuation.C
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
def cT (S : Setup C M) (j : MaximalParabolicIndex n) (φ : AdelicMetaplecticGroup C M → ℂ) (x : AdelicMetaplecticGroup C M) : ℂ :=
  ∫ u in S.E j, (γH C M (lev u.1))⁻¹ * φ (uH C M u.1 * x) ∂S.ν j
theorem adelicLevi_rational₂ (γ : GL (Fin n) F) : (mA (rationalToAdelicGL₃ γ) : GA F S0 n) = ιG S0 (mS γ) := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_ <;>
    simp only [mA, ιG, toLocalProductGroup, spMap_siegelLevi] <;> rfl
end EisensteinContinuation.C
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
def SymplecticReductionTheory (S0 : Finset (Pl F)) (n : ℕ) : Prop := 1 ≤ n → ∃ (Ω : Set (GA F S0 n)) (t : ℝ), IsΩ Ω ∧ 0 < t ∧
  ∀ g, ∃ γ j a, InSiegelSetWithMaxRoot Ω t (ιG S0 γ * g) j a
theorem abDet_AD {τ : Fin n → ℝ} {d : AdelicGL F S0 (Fin n)} (h : IsArchimedeanDiagonal τ d) :
    abDet d = Real.exp (Fintype.card (InfinitePlace F) * ∑ i, τ i) := by
  rw [abDet, h.1, h.2, det_diagonal]
  simp [finiteAdelicAbs_one, semilocalAbs, Prod.fst_prod, Prod.snd_prod, Finset.prod_apply, ← Real.exp_sum, Real.exp_nat_mul]
end EisensteinContinuation.C
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
section q
variable {A : Type} [CommRing A] {j : ℕ}
theorem mS_mem_unipotentRadicalSp_wtQ {a : GL (Fin n) A} (h : Rad (om n j) a.val) : mS a ∈ unipotentRadicalSp (maximalParabolicWeight n j) A := mem_unipotentRadicalSp.2 (by
  have h' := h.inv (Units.inv_mul a)
  rintro (x | x) (y | y) e
  · simpa [mS, Matrix.one_apply] using h x y e
  · simp [mS]
  · simp [mS]
  · have := h' y x (by simp only [maximalParabolicWeight, om, Sum.elim_inr] at e ⊢; split_ifs at e ⊢ <;> omega)
    simpa [mS, Matrix.one_apply, eq_comm] using this)
theorem nS_mem_unipotentRadicalSp_wtQ_iff {b : Sym n A} : nS b ∈ unipotentRadicalSp (maximalParabolicWeight n j) A ↔ ∀ x y : Fin n, j ≤ x → j ≤ y → b.1 x y = 0 := by
  rw [mem_unipotentRadicalSp]
  refine ⟨fun h x y hx hy => by simpa [nS] using h (.inl x) (.inr y) (by simp [maximalParabolicWeight, hx.not_gt, hy.not_gt]), fun h => ?_⟩
  rintro (x | x) (y | y) e
  · simp [nS, Matrix.one_apply]
  · have : j ≤ x ∧ j ≤ y := by simp only [maximalParabolicWeight, Sum.elim_inr, Sum.elim_inl] at e; split_ifs at e <;> omega
    simpa [nS] using h x y this.1 this.2
  · simp [nS]
  · simp [nS, Matrix.one_apply]
theorem Q_m {a : GL (Fin n) A} {v} (hv : v ∈ unipotentRadicalSp (maximalParabolicWeight n n) A) (h : mS a * v ∈ unipotentRadicalSp (maximalParabolicWeight n j) A) :
    Rad (om n j) a.val := fun x y e => by
  obtain ⟨b, rfl⟩ := mem_siegelRadical_iff.1 hv
  have := mem_unipotentRadicalSp.1 h (.inl x) (.inl y) e
  rw [siegelLevi_mul_siegelUnipotent_val] at this
  simpa [Matrix.one_apply] using this
end q
open WhittakerFunctionals in
theorem cocompact_rational_radical_generalLinear (wt : Fin n → ℤ) : ∃ K : Set (AdelicGL F S0 (Fin n)), IsCompact K ∧ ∀ u ∈ adelicUnipotentRadicalGL F S0 (Fin n) wt,
    ∃ γ : GL (Fin n) F, Rad wt γ.val ∧ rationalToAdelicGL₃ γ * u ∈ K := by
  obtain ⟨C, c1, c0, c2, c3⟩ := cocompact_A (F := F) (S0 := S0)
  obtain ⟨K1, k1, l1⟩ := cpt_GL (ι := Fin n) (c1.image continuous_fst)
  obtain ⟨K2, k2, l2⟩ := cpt_GL (ι := Fin n) (c1.image continuous_snd)
  refine ⟨_, k1.prod k2, fun u hu => ?_⟩
  obtain ⟨r1, r2⟩ := mem_adelicRadicalGL_iff.1 hu
  let g : Matrix (Fin n) (Fin n) (RR F S0 × Af F S0) := fun a b => (u.1.val a b, u.2.val a b)
  have rg : Rad wt g := fun a b h => by
    simp only [g, r1 a b h, r2 a b h]; by_cases e : a = b <;> simp [one_apply, e]
  obtain ⟨γ, h1, h2⟩ := rad_reduce (toA F S0) c3 wt rg (∑ a, ∑ b, (wt a - wt b).toNat)
  have hall : ∀ a b, (γ.map (toA F S0) * g) a b ∈ C := fun a b => by
    by_cases h : wt b < wt a
    · refine h2 a b h ((Int.self_le_toNat _).trans (Int.ofNat_le.2 ?_))
      exact (Finset.single_le_sum (f := fun b => (wt a - wt b).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, (wt a - wt b).toNat)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    · rw [((h1.map _).mul rg) a b (not_lt.1 h), one_apply]; split_ifs <;> assumption
  let γ' : GL (Fin n) F := GeneralLinearGroup.mkOfDetNeZero γ (by rw [h1.det]; exact one_ne_zero)
  have m : rationalToAdelicGL₃ γ' ∈ adelicUnipotentRadicalGL F S0 (Fin n) wt := mem_adelicRadicalGL_iff.2 ⟨h1.map _, h1.map _⟩
  obtain ⟨t1, t2⟩ := mem_adelicRadicalGL_iff.1 ((adelicUnipotentRadicalGL F S0 (Fin n) wt).mul_mem m hu)
  refine ⟨γ', h1, l1 _ t1.det fun a b => ⟨_, hall a b, ?_⟩, l2 _ t2.det fun a b => ⟨_, hall a b, ?_⟩⟩
  · rw [mul_apply, Prod.fst_sum]; rfl
  · rw [mul_apply, Prod.snd_sum]; rfl
theorem adelicLevi_mem_radical_maximalParabolic {j} {a : AdelicGL F S0 (Fin n)} (h : a ∈ adelicUnipotentRadicalGL F S0 (Fin n) (om n j)) : mA a ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j) :=
  mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => mS_mem_unipotentRadicalSp_wtQ ((mem_adelicRadicalGL_iff.1 h).1.map _), fun _ => mS_mem_unipotentRadicalSp_wtQ ((mem_adelicRadicalGL_iff.1 h).1.map _), mS_mem_unipotentRadicalSp_wtQ (mem_adelicRadicalGL_iff.1 h).2⟩
open WhittakerFunctionals in
theorem inQ : UnipotentQuotientCompact (F := F) S0 n := fun j => by
  classical
  have := locallyCompactSpace_closed_subgroup (isClosed_adelicRadicalSp (S0 := S0) (maximalParabolicWeight n j.1))
  obtain ⟨K, hK, hL⟩ := cocompact_rational_radical_generalLinear (F := F) (S0 := S0) (om n j.1)
  obtain ⟨C, c1, c0, c2, c3⟩ := cocompact_A (F := F) (S0 := S0)
  have hM : IsCompact {b : Sym n (RR F S0 × Af F S0) | ∀ i j, b.1 i j ∈ C} := by
    exact sym_closedEmb.isCompact_preimage (isCompact_pi_infinite
      (s := fun _ : Fin n => {r : Fin n → _ | ∀ b, r b ∈ C}) fun _ => isCompact_pi_infinite fun _ => c1)
  let N : Sym n (RR F S0 × Af F S0) → GA F S0 n := fun b =>
    ((fun w => nS (symMap ((evR w).comp (RingHom.fst _ _)) b),
      fun v => nS (symMap ((evS v).comp (RingHom.fst _ _)) b)), nS (symMap (RingHom.snd _ _) b))
  have sc : ∀ {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
      (f : A →+* B), Continuous f → Continuous (symMap (n := n) f) := fun f hf =>
    (continuous_subtype_val.matrix_map hf).subtype_mk _
  have Nc : Continuous N :=
    ((continuous_pi fun w => continuous_siegelUnipotent.comp (sc _ ((continuous_apply w).comp continuous_fst.fst))).prodMk
      (continuous_pi fun v => continuous_siegelUnipotent.comp (sc _ ((continuous_apply v).comp continuous_fst.snd)))).prodMk
      (continuous_siegelUnipotent.comp (sc _ continuous_snd))
  refine exists_quotient_measure_of_cocompact ((isClosed_adelicRadicalSp _).isClosedEmbedding_subtypeVal.isCompact_preimage
    ((hM.image Nc).mul (hK.image E4.continuous_adelicSiegelLevi))) fun u => ?_
  obtain ⟨a, hv⟩ : ∃ a, (mA a)⁻¹ * u.1 ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n) := ⟨_, (lev_spec j.2.2 u.2).2⟩
  have ha : a ∈ adelicUnipotentRadicalGL F S0 (Fin n) (om n j.1) := by
    obtain ⟨p1, p2, p3⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hv
    obtain ⟨q1, q2, q3⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 ((mul_inv_cancel_left (mA a) u.1).symm ▸ u.2)
    refine mem_adelicRadicalGL_iff.2 ⟨fun x y e => Prod.ext (funext fun w => ?_) (funext fun w => ?_), Q_m p3 q3⟩
    · refine (Q_m (p1 w) (q1 w) x y e).trans ?_
      by_cases h : x = y <;> simp [one_apply, h]
    · refine (Q_m (p2 w) (q2 w) x y e).trans ?_
      by_cases h : x = y <;> simp [one_apply, h]
  obtain ⟨γ, g1, g2⟩ := hL a ha
  have mγ : rationalToAdelicGL₃ γ ∈ adelicUnipotentRadicalGL F S0 (Fin n) (om n j.1) := mem_adelicRadicalGL_iff.2 ⟨g1.map _, g1.map _⟩
  obtain ⟨v, hv1, hv2, ev⟩ : ∃ v, v ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n) ∧ v ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j.1) ∧
      mA (rationalToAdelicGL₃ γ) * u.1 = v * mA (rationalToAdelicGL₃ γ * a) :=
    ⟨_, mA_conj_mem_siegelRadical (rationalToAdelicGL₃ γ * a) hv, by
      have := adelicLevi_mem_radical_maximalParabolic (mul_mem mγ ha)
      exact mul_mem (mul_mem this (mul_mem (inv_mem (adelicLevi_mem_radical_maximalParabolic ha)) u.2)) (inv_mem this), by rw [adelicSiegelLevi_mul]; group⟩
  obtain ⟨a1, a2, a3⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hv1
  choose b1 e1 using fun w => mem_siegelRadical_iff.1 (a1 w)
  choose b2 e2 using fun v => mem_siegelRadical_iff.1 (a2 v)
  obtain ⟨b3, e3⟩ := mem_siegelRadical_iff.1 a3
  obtain ⟨z1, z2, z3⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hv2
  let b : Sym n (RR F S0 × Af F S0) := ⟨fun i j => ((fun w => (b1 w).1 i j, fun v => (b2 v).1 i j), b3.1 i j),
    IsSymm.ext fun i j => Prod.ext (Prod.ext (funext fun w => (show (b1 w).1.IsSymm from (b1 w).2).apply i j)
      (funext fun v => (show (b2 v).1.IsSymm from (b2 v).2).apply i j)) ((show b3.1.IsSymm from b3.2).apply i j)⟩
  have b0 : ∀ x y : Fin n, j.1 ≤ x → j.1 ≤ y → b.1 x y = 0 := fun x y hx hy =>
    Prod.ext (Prod.ext (funext fun w => nS_mem_unipotentRadicalSp_wtQ_iff.1 (e1 w ▸ z1 w) x y hx hy)
      (funext fun w => nS_mem_unipotentRadicalSp_wtQ_iff.1 (e2 w ▸ z2 w) x y hx hy)) (nS_mem_unipotentRadicalSp_wtQ_iff.1 (e3 ▸ z3) x y hx hy)
  obtain ⟨q, q0, hq⟩ : ∃ q : RR F S0 × Af F S0 → F, q 0 = 0 ∧ ∀ x, x + toA F S0 (q x) ∈ C := by
    choose q hq using c3
    refine ⟨fun x => if x = 0 then 0 else q x, by simp, fun x => ?_⟩
    by_cases h : x = 0
    · simpa [h] using c0
    · simpa [h] using hq x
  have bs : ∀ i j, b.1 j i = b.1 i j := (show b.1.IsSymm from b.2).apply
  let β : Sym n F := ⟨fun i j => q (b.1 i j), IsSymm.ext fun i j => congrArg q (bs i j)⟩
  refine ⟨⟨ιG S0 (nS β) * mA (rationalToAdelicGL₃ γ), mul_mem (rationalEmbedding_mem_adelicUnipotentRadicalSp.2 (nS_mem_unipotentRadicalSp_wtQ_iff.2 fun x y hx hy =>
    (congrArg q (b0 x y hx hy)).trans q0)) (adelicLevi_mem_radical_maximalParabolic mγ)⟩, mul_mem (mem_ΓG.2 ⟨_, rfl⟩) (mem_ΓG.2 ⟨_, (adelicLevi_rational₂ γ).symm⟩),
    _, ⟨symMap (toA F S0) β + b, fun i j => by rw [add_comm]; exact hq _, rfl⟩, _, ⟨_, g2, rfl⟩, ?_⟩
  show _ = ιG S0 (nS β) * mA (rationalToAdelicGL₃ γ) * u.1
  rw [mul_assoc, ev, ← mul_assoc]
  refine congrArg (· * _) (Prod.ext (Prod.ext (funext fun w => ?_) (funext fun v => ?_)) ?_)
  · change _ = spMap (re w) (nS β) * v.1.1 w
    rw [e1, spMap_siegelUnipotent, ← siegelUnipotent_add₂]; rfl
  · change _ = spMap (toV _) (nS β) * _
    erw [e2, spMap_siegelUnipotent, ← siegelUnipotent_add₂]; rfl
  · change _ = spMap (toFiniteAdelesAway F S0) (nS β) * v.2
    rw [e3, spMap_siegelUnipotent, ← siegelUnipotent_add₂]; rfl
end EisensteinContinuation.C
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
section ring
variable {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem diag_inv {a b : Matrix ι ι A} (h : a.IsDiag) (e : a * b = 1) : b.IsDiag ∧ ∀ i, a i i * b i i = 1 := by
  have k : ∀ i j, a i i * b i j = (1 : Matrix ι ι A) i j := fun i j => by
    rw [← e]; conv_rhs => rw [← h.diagonal_diag, diagonal_mul]
    rfl
  have k1 : ∀ i, a i i * b i i = 1 := fun i => by simpa using k i i
  refine ⟨fun i j hij => ?_, k1⟩
  have := k i j
  rw [one_apply_ne hij] at this
  show b i j = 0
  rw [← one_mul (b i j), ← k1 i, mul_right_comm, this, zero_mul]
theorem isDiag_mS {a : GL (Fin n) A} (h : a.val.IsDiag) : (mS a).val.IsDiag := by
  rw [siegelLevi_val]; exact IsDiag.fromBlocks h (diag_inv h a.mul_inv).1.transpose
theorem rad_conj_diag {wt} {g x : Sp n A} (h : g.val.IsDiag) (hx : x ∈ unipotentRadicalSp wt A) : g * x * g⁻¹ ∈ unipotentRadicalSp wt A := by
  obtain ⟨h1, h2⟩ := diag_inv h (b := (g⁻¹).val) (congrArg Subtype.val (mul_inv_cancel g))
  refine mem_unipotentRadicalSp.2 fun a b e => ?_
  show (g.val * x.val * (g⁻¹).val) a b = _
  rw [← h.diagonal_diag, ← h1.diagonal_diag, mul_diagonal, diagonal_mul, mem_unipotentRadicalSp.1 hx a b e]
  by_cases e : a = b
  · subst e; simpa using h2 a
  · simp [e]
theorem diag_comm {a b : GL ι A} (h : a.val.IsDiag) (h' : b.val.IsDiag) : a * b = b * a := Units.ext (by
  rw [Units.val_mul, Units.val_mul, ← h.diagonal_diag, ← h'.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [mul_comm])
theorem rad_diag_entry {wt} {g x : Sp n A} (h : g.val.IsDiag) (hx : x ∈ unipotentRadicalSp wt A) (i) :
    (x * g).val i i = g.val i i := by
  show (x.val * g.val) i i = _
  conv_lhs => rw [← h.diagonal_diag, mul_diagonal, mem_unipotentRadicalSp.1 hx i i le_rfl]
  simp
end ring
theorem tμ0 {v : Pl F} : tμ n v 0 = 1 := Units.ext (by simp [tμ, diagonalGL_val])
def IsAdelicDiagonal (d : AdelicGL F S0 (Fin n)) : Prop := d.1.val.IsDiag ∧ d.2.val.IsDiag
theorem adelic_iwasawa_borel_symplectic (y : GA F S0 n) : ∃ x ∈ adelicUnipotentRadicalSp S0 (wtB n), ∃ d, IsAdelicDiagonal d ∧ ∃ k ∈ AdelicMaximalCompactSp S0 n, y = x * mA d * k := by
  choose x T k hk e using fun w => HeightCountXiIntegral.iwasawa_decomposition_sp_real (y.1.1 w)
  choose x' hx' μ k' hk' e' using fun v : S0 => iwasawa_decomposition_symplectic_local (y.1.2 v)
  have h : ∀ v : Pf F S0, ∃ x ∈ unipotentRadicalSp (wtB n) (Fv F v.1), ∃ μ, ∃ k ∈ Kv n v.1,
      spMap (finiteAdeleEval v) y.2 = x * mS (tμ n v.1 μ) * k ∧ (spMap (finiteAdeleEval v) y.2 ∈ Kv n v.1 → x = 1 ∧ μ = 0) := fun v => by
    by_cases h : spMap (finiteAdeleEval v) y.2 ∈ Kv n v.1
    · exact ⟨1, one_mem _, 0, _, h, by simp [tμ0], fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨a, b, μ, k, hk, e⟩ := iwasawa_decomposition_symplectic_local (spMap (finiteAdeleEval v) y.2)
      exact ⟨a, b, μ, k, hk, e, fun h' => absurd h' h⟩
  choose x2 hx2 μ2 k2 hk2 e2 h2 using h
  obtain ⟨A, hA⟩ := exists_finiteAdelicGL_map_eq (fun v => tμ n v.1 (μ2 v)) ((eventually_spMap_evf_mem_Kv y.2).mono fun v hv => by
    rw [(h2 v hv).2, tμ0]; exact one_mem _)
  obtain ⟨u, hu⟩ := exists_finiteAdelicSp_map_eq x2 ((eventually_spMap_evf_mem_Kv y.2).mono fun v hv => by rw [(h2 v hv).1]; simp)
  obtain ⟨A', h3, h4⟩ := exists_semilocalGL_of_components (fun w => dg fun i => Units.mk0 (Real.exp (T w i)) (Real.exp_ne_zero _))
    fun v => tμ n v.1 (μ v)
  refine ⟨((fun w => (x w).1, x'), u), mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun w => (x w).2, hx', mem_unipotentRadicalSp.2 (radical_iff_forall_finiteAdeleEval.2 fun v =>
    mem_unipotentRadicalSp.1 (show spMap (finiteAdeleEval v) u ∈ _ from hu v ▸ hx2 v))⟩, (A', A), ⟨fun i j hij => Prod.ext (funext fun w => ?_)
    (funext fun v => ?_), fun i j hij => Subtype.ext (funext fun v => ?_)⟩, ((k, k'), (u * mS A)⁻¹ * y.2),
    ⟨hk, hk', mem_Kf.2 fun v => ?_⟩, Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) (mul_inv_cancel_left _ _).symm⟩
  · exact (congrArg (·.val i j) (h3 w)).trans (diagonal_apply_ne _ hij)
  · exact (congrArg (·.val i j) (h4 v)).trans (diagonal_apply_ne _ hij)
  · exact (congrArg (·.val i j) (hA v)).trans (diagonal_apply_ne _ hij)
  · rw [spMap_mul, spMap_inv, spMap_mul, spMap_siegelLevi, hA, hu, e2, inv_mul_cancel_left]; exact hk2 v
  · rw [e, ← mul_assoc, dgR, ← h3]; rfl
  · rw [e', ← h4]; rfl
theorem mA_conj_mem_radA_wtB {d : AdelicGL F S0 (Fin n)} (h : IsAdelicDiagonal d) {x : GA F S0 n} (hx : x ∈ adelicUnipotentRadicalSp S0 (wtB n)) :
    mA d * x * (mA d)⁻¹ ∈ adelicUnipotentRadicalSp S0 (wtB n) := by
  obtain ⟨a, b, c⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hx
  exact mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun w => rad_conj_diag (isDiag_mS (h.1.map (map_zero _))) (a w),
    fun w => rad_conj_diag (isDiag_mS (h.1.map (map_zero _))) (b w), rad_conj_diag (isDiag_mS h.2) c⟩
theorem cpt_diag {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] {C : Set A}
    (hC : IsCompact C) : ∃ K : Set (GL (Fin n) A), IsCompact K ∧ (∀ g ∈ K, g.val.IsDiag) ∧
      ∀ g : GL (Fin n) A, g.val.IsDiag → (∀ i, g.val i i ∈ C) → (∀ i, (g⁻¹).val i i ∈ C) → g ∈ K := by
  have hM : IsCompact {m : Matrix (Fin n) (Fin n) A | ∀ a b, m a b ∈ if a = b then C else {0}} :=
    isCompact_pi_infinite (s := fun a : Fin n => {r : Fin n → A | ∀ b, r b ∈ if a = b then C else {0}})
      fun _ => isCompact_pi_infinite fun _ => by split_ifs; exacts [hC, isCompact_singleton]
  have k : ∀ m : Matrix (Fin n) (Fin n) A, m.IsDiag → (∀ i, m i i ∈ C) →
      ∀ a b, m a b ∈ if a = b then C else {0} := fun m h1 h2 a b => by
    split_ifs with e
    · exact e ▸ h2 a
    · exact h1 e
  exact ⟨_, gl_closedEmb.isCompact_preimage (hM.prod hM), fun g hg a b e => by simpa [e] using hg.1 a b,
    fun g h1 h2 h3 => ⟨k _ h1 h2, k _ (diag_inv h1 g.mul_inv).1 h3⟩⟩
theorem cpt_torus {Kc : Set (GA F S0 n)} (hK : IsCompact Kc) : ∃ D : Set (AdelicGL F S0 (Fin n)), IsCompact D ∧
    (∀ d ∈ D, IsAdelicDiagonal d) ∧ ∀ x ∈ adelicUnipotentRadicalSp S0 (wtB n), ∀ d, IsAdelicDiagonal d → x * mA d ∈ Kc → d ∈ D := by
  let e1 : Fin n ⊕ Fin n → GA F S0 n → RR F S0 := fun i g => (fun w => (g.1.1 w).val i i, fun v => (g.1.2 v).val i i)
  let e2 : Fin n ⊕ Fin n → GA F S0 n → Af F S0 := fun i g => g.2.val i i
  have c1 : ∀ i, Continuous (e1 i) := fun i =>
    (continuous_pi fun w => (continuous_symplectic_entry i i).comp (by fun_prop)).prodMk
      (continuous_pi fun w => (continuous_symplectic_entry i i).comp (by fun_prop))
  have c2 : ∀ i, Continuous (e2 i) := fun i => (continuous_symplectic_entry i i).comp continuous_snd
  obtain ⟨K1, a1, a2, a3⟩ := cpt_diag (n := n) (isCompact_iUnion fun i => hK.image (c1 i))
  obtain ⟨K2, b1, b2, b3⟩ := cpt_diag (n := n) (isCompact_iUnion fun i => hK.image (c2 i))
  refine ⟨K1 ×ˢ K2, a1.prod b1, fun d h => ⟨a2 _ h.1, b2 _ h.2⟩, fun x hx d hd h => ?_⟩
  obtain ⟨p, q, r⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hx
  have f1 : ∀ i, e1 i (x * mA d) = e1 i (mA d) := fun i => Prod.ext
    (funext fun w => rad_diag_entry (isDiag_mS (hd.1.map (map_zero _))) (p w) i)
    (funext fun w => rad_diag_entry (isDiag_mS (hd.1.map (map_zero _))) (q w) i)
  have f2 : ∀ i, e2 i (x * mA d) = e2 i (mA d) := fun i => rad_diag_entry (isDiag_mS hd.2) r i
  exact ⟨a3 _ hd.1 (fun i => Set.mem_iUnion.2 ⟨.inl i, _, h, f1 _⟩) fun i => Set.mem_iUnion.2 ⟨.inr i, _, h, f1 _⟩,
    b3 _ hd.2 (fun i => Set.mem_iUnion.2 ⟨.inl i, _, h, f2 _⟩) fun i => Set.mem_iUnion.2 ⟨.inr i, _, h, f2 _⟩⟩
open WhittakerFunctionals in
theorem cocompact_rational_maximal_unipotent : ∃ K : Set (GA F S0 n), IsCompact K ∧ K ⊆ adelicUnipotentRadicalSp S0 (wtB n) ∧ ∀ u ∈ adelicUnipotentRadicalSp S0 (wtB n),
    ∃ γ, ιG S0 γ * u ∈ K := by
  obtain ⟨K, hK, hL⟩ := cocompact_rational_radical_generalLinear (F := F) (S0 := S0) (n := n) fun i => -(i : ℤ)
  obtain ⟨C, c1, c0, c2, c3⟩ := cocompact_A (F := F) (S0 := S0)
  have hM : IsCompact {b : Sym n (RR F S0 × Af F S0) | ∀ i j, b.1 i j ∈ C} := by
    exact sym_closedEmb.isCompact_preimage (isCompact_pi_infinite
      (s := fun _ : Fin n => {r : Fin n → _ | ∀ b, r b ∈ C}) fun _ => isCompact_pi_infinite fun _ => c1)
  let N : Sym n (RR F S0 × Af F S0) → GA F S0 n := fun b =>
    ((fun w => nS (symMap ((evR w).comp (RingHom.fst _ _)) b),
      fun v => nS (symMap ((evS v).comp (RingHom.fst _ _)) b)), nS (symMap (RingHom.snd _ _) b))
  have sc : ∀ {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
      (f : A →+* B), Continuous f → Continuous (symMap (n := n) f) := fun f hf =>
    (continuous_subtype_val.matrix_map hf).subtype_mk _
  have Nc : Continuous N :=
    ((continuous_pi fun w => continuous_siegelUnipotent.comp (sc _ ((continuous_apply w).comp continuous_fst.fst))).prodMk
      (continuous_pi fun v => continuous_siegelUnipotent.comp (sc _ ((continuous_apply v).comp continuous_fst.snd)))).prodMk
      (continuous_siegelUnipotent.comp (sc _ continuous_snd))
  refine ⟨_, ((hM.image Nc).mul (hK.image E4.continuous_adelicSiegelLevi)).inter_right (isClosed_adelicRadicalSp (wtB n)), Set.inter_subset_right,
    fun u hu => ?_⟩
  obtain ⟨a, ha, v', hv, rfl⟩ := E6.exists_borelRadical_decomposition hu
  obtain ⟨γ, g1, g2⟩ := hL a ha
  have mγ : rationalToAdelicGL₃ γ ∈ LeviUnipotentRadical F S0 n := mem_adelicRadicalGL_iff.2 ⟨g1.map _, g1.map _⟩
  obtain ⟨v, hv1, ev⟩ : ∃ v, v ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n) ∧ mA (rationalToAdelicGL₃ γ) * (mA a * v') = v * mA (rationalToAdelicGL₃ γ * a) :=
    ⟨_, mA_conj_mem_siegelRadical (rationalToAdelicGL₃ γ * a) hv, by rw [adelicSiegelLevi_mul]; group⟩
  obtain ⟨a1, a2, a3⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hv1
  choose b1 e1 using fun w => mem_siegelRadical_iff.1 (a1 w)
  choose b2 e2 using fun v => mem_siegelRadical_iff.1 (a2 v)
  obtain ⟨b3, e3⟩ := mem_siegelRadical_iff.1 a3
  let b : Sym n (RR F S0 × Af F S0) := ⟨fun i j => ((fun w => (b1 w).1 i j, fun v => (b2 v).1 i j), b3.1 i j),
    IsSymm.ext fun i j => Prod.ext (Prod.ext (funext fun w => (show (b1 w).1.IsSymm from (b1 w).2).apply i j)
      (funext fun v => (show (b2 v).1.IsSymm from (b2 v).2).apply i j)) ((show b3.1.IsSymm from b3.2).apply i j)⟩
  choose q hq using c3
  have bs : ∀ i j, b.1 j i = b.1 i j := (show b.1.IsSymm from b.2).apply
  let β : Sym n F := ⟨fun i j => q (b.1 i j), IsSymm.ext fun i j => congrArg q (bs i j)⟩
  refine ⟨nS β * mS γ, ⟨_, ⟨symMap (toA F S0) β + b, fun i j => by rw [add_comm]; exact hq _, rfl⟩, _, ⟨_, g2, rfl⟩, ?_⟩, ?_⟩
  · rw [ιG_mul, ← adelicLevi_rational₂, mul_assoc, ev, ← mul_assoc]
    refine congrArg (· * _) (Prod.ext (Prod.ext (funext fun w => ?_) (funext fun v => ?_)) ?_)
    · change _ = spMap (re w) (nS β) * v.1.1 w
      rw [e1, spMap_siegelUnipotent, ← siegelUnipotent_add₂]; rfl
    · change _ = spMap (toV _) (nS β) * _
      erw [e2, spMap_siegelUnipotent, ← siegelUnipotent_add₂]; rfl
    · change _ = spMap (toFiniteAdelesAway F S0) (nS β) * v.2
      rw [e3, spMap_siegelUnipotent, ← siegelUnipotent_add₂]; rfl
  · rw [ιG_mul, ← adelicLevi_rational₂]
    exact mul_mem (mul_mem (rationalEmbedding_mem_adelicUnipotentRadicalSp.2 (siegelUnipotent_mem_unipotentRadical_wtB _)) (E6.adelicSiegelLevi_mem_borelRadical mγ)) hu
end EisensteinContinuation.C
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
open WhittakerFunctionals in
theorem dirichlet {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ y : RR F S0 × Af F S0, ∃ p : ℕ, 1 ≤ p ∧ p ≤ N ∧ ∃ q : F,
    (∀ w, |re w q + p * y.1.1 w| ≤ δ) ∧ (∀ v : S0, ‖toV v.1 q + p * y.1.2 v‖ ≤ 1) ∧
      ∀ v, ‖toV v.1 q + p * finiteAdeleEval v y.2‖ ≤ 1 := by
  obtain ⟨C, c1, -, -, c3⟩ := cocompact_A (F := F) (S0 := S0)
  have hV : {s : RR F S0 × Af F S0 | (∀ w, |s.1.1 w| ≤ δ) ∧ (∀ v, ‖s.1.2 v‖ ≤ 1) ∧ ∀ v, ‖finiteAdeleEval v s.2‖ ≤ 1} ∈ 𝓝 0 := by
    refine inter_mem (eventually_all.2 fun w => ?_) (inter_mem (eventually_all.2 fun w => ?_) ?_)
    · exact ((by fun_prop : Continuous fun s : RR F S0 × Af F S0 => |s.1.1 w|).tendsto' 0 0 (by simp)).eventually
        (eventually_le_nhds hδ)
    · exact ((by fun_prop : Continuous fun s : RR F S0 × Af F S0 => ‖s.1.2 w‖).tendsto' 0 0 (by simp)).eventually
        (eventually_le_nhds one_pos)
    · exact mem_of_superset ((isOpen_integralFiniteAdeles₃.preimage continuous_snd).mem_nhds (zero_mem (IntegralFiniteAdeles₃ F S0)))
        fun s hs => mem_integralFiniteAdeles_iff.1 hs
  obtain ⟨V, hV', h⟩ := exists_nhds_half_neg hV
  obtain ⟨t, -, ht⟩ := c1.elim_nhds_subcover (fun x => {y | y - x ∈ V}) fun x _ =>
    ((continuous_sub_right x).tendsto' x 0 (sub_self x)) hV'
  refine ⟨t.card, fun y => ?_⟩
  choose q hq using c3
  have : ∀ i : ℕ, ∃ x ∈ t, (i : _) * y + toA F S0 (q (i * y)) - x ∈ V := fun i => by
    simpa using Set.mem_iUnion₂.1 (ht (hq (i * y)))
  choose x hx hx' using this
  have key : ∀ i j : ℕ, i < j → j < t.card + 1 → x i = x j → ∃ p : ℕ, 1 ≤ p ∧ p ≤ t.card ∧ ∃ q : F,
      (∀ w, |re w q + p * y.1.1 w| ≤ δ) ∧ (∀ v : S0, ‖toV v.1 q + p * y.1.2 v‖ ≤ 1) ∧
        ∀ v, ‖toV v.1 q + p * finiteAdeleEval v y.2‖ ≤ 1 := fun i j hij hj e => by
    have := h _ (hx' j) _ (hx' i)
    rw [e, show ∀ a b c d x : RR F S0 × Af F S0, a + b - x - (c + d - x) = (b - d) + (a - c) by intros; ring,
      ← map_sub, ← sub_mul, ← Nat.cast_sub hij.le] at this
    refine ⟨j - i, by omega, by omega, _, this.1, this.2.1, fun v => ?_⟩
    have := this.2.2 v
    rwa [Prod.snd_add, Prod.snd_mul, map_add, map_mul, Prod.snd_natCast, map_natCast] at this
  obtain ⟨i, hi, j, hj, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (t.card + 1))
    (t := t) (by simp) (f := x) fun i _ => hx i
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h (Finset.mem_range.1 hj) e
  · exact key j i h (Finset.mem_range.1 hi) e.symm
section ring
variable {A : Type} [CommRing A] {z : Fin n}
def sl2 (z : Fin n) (a b c d : A) (h : a * d - b * c = 1) : Sp n A :=
  ⟨fromBlocks (diagonal (Function.update 1 z a)) (diagonal (Pi.single z b)) (diagonal (Pi.single z c))
    (diagonal (Function.update 1 z d)), by
    rw [SymplecticGroup.mem_iff]
    simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, diagonal_transpose, diagonal_mul_diagonal,
      fromBlocks_inj, diagonal_neg, diagonal_add, ← diagonal_one, ← diagonal_zero, diagonal_eq_diagonal_iff]
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> by_cases e : i = z <;> simp [e] <;>
      first | ring1 | linear_combination h | linear_combination -h⟩
theorem bottom (hz : ∀ i, i ≤ z) {S : Sp n A} {p q : A} (h1 : S.val.toBlocks₂₁ = diagonal (Pi.single z p))
    (h2 : S.val.toBlocks₂₂ = diagonal (Function.update 1 z q)) {u : GL (Fin n) A} (hu : UniT u) (b : Sym n A) :
    ∃ L : Matrix (Fin n) (Fin n) A, L.det = 1 ∧
      (S * (mS u * nS b)).val.toBlocks₂₁ = L * diagonal (Pi.single z p) ∧
      (S * (mS u * nS b)).val.toBlocks₂₂ = L * diagonal (Function.update 1 z (q + p * b.1 z z)) := by
  have e : (S * (mS u * nS b)).val = S.val * (mS u * nS b).val := rfl
  have hr : diagonal (Pi.single z p) * u.val = diagonal (Pi.single z p) := by
    ext i j
    rw [diagonal_mul]
    by_cases h : i = z
    · subst h; rw [hu _ _ (hz j)]; by_cases h : i = j <;> simp [h, one_apply]
    · simp [h, diagonal_apply]
  rw [e, ← fromBlocks_toBlocks S.val, h1, h2, siegelLevi_mul_siegelUnipotent_val, fromBlocks_multiply, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc, hr]
  set Y := diagonal (Pi.single z p) * b.1 + diagonal (Function.update 1 z q) * (u⁻¹).valᵀ
  have hY : ∀ i j, Y i j = Pi.single (M := fun _ => A) z p i * b.1 i j + Function.update (1 : Fin n → A) z q i * (u⁻¹).val j i :=
    fun i j => by simp [Y, diagonal_mul]
  refine ⟨Y.updateCol z (Pi.single z 1), ?_, ?_, ?_⟩
  · rw [det_of_isLowerTriangular _ fun i j hij => ?_]
    · refine Finset.prod_eq_one fun i _ => ?_
      by_cases h : i = z
      · simp [h]
      · simp [h, hY, hu.inv i i le_rfl]
    · have hij : i < j := hij
      have : i ≠ z := (hij.trans_le (hz j)).ne
      by_cases h : j = z
      · simp [h, this]
      · simp [h, this, hY, hu.inv j i hij.le, hij.ne']
  · ext i j
    rw [mul_diagonal]
    by_cases h : j = z
    · subst h; by_cases h : i = j <;> simp [h]
    · simp [h, diagonal_apply]; rintro rfl; simp [h]
  · ext i j
    rw [mul_diagonal]
    by_cases h : j = z
    · subst h
      rw [hY, hu.inv _ _ (hz i)]
      by_cases h : i = j
      · subst h; simp [add_comm]
      · simp [h, Ne.symm h]
    · simp [h]
end ring
theorem one_le_Hv_of_integral_lower_blocks {v : Pl F} {g : Sp n (Fv F v)} {L X Y : Matrix (Fin n) (Fin n) (Fv F v)} (hL : L.det = 1)
    (h1 : g.val.toBlocks₂₁ = L * X) (h2 : g.val.toBlocks₂₂ = L * Y) (hX : IsIntegralMatrix₃ v X) (hY : IsIntegralMatrix₃ v Y) : 1 ≤ LocalIwasawaHeight g := by
  obtain ⟨c, β, k, hk, e⟩ := iwasawa_Siegel g
  have e1 : (mS c * nS β).val = g.val * (k⁻¹).val := congrArg Subtype.val (show mS c * nS β = g * k⁻¹ by rw [e]; group)
  have e2 := congrArg toBlocks₂₂ e1
  rw [siegelLevi_mul_siegelUnipotent_val, ← fromBlocks_toBlocks g.val, ← fromBlocks_toBlocks (k⁻¹).val, fromBlocks_multiply,
    toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₂, h1, h2, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add] at e2
  have k1 := mem_integralSp_iff.1 (inv_mem hk)
  have := IsIntegralMatrix₃.det ((hX.mul fun i j => k1 (.inl i) (.inr j)).add (hY.mul fun i j => k1 (.inr i) (.inr j)))
  have e3 := congrArg (‖det ·‖) e2
  simp only [det_mul, hL, one_mul, det_transpose] at e3
  have e4 : ‖c.val.det‖ * ‖(c⁻¹).val.det‖ = 1 := by rw [← norm_mul, ← det_mul, Units.mul_inv, det_one, norm_one]
  rw [e, localHeight_iwasawa_eq_norm_det _ _ hk, ← e4]
  exact mul_le_of_le_one_right (norm_nonneg _) (e3.trans_le this)
theorem int_diag {v : Pl F} {d : Fin n → Fv F v} (h : ∀ i, ‖d i‖ ≤ 1) : IsIntegralMatrix₃ v (diagonal d) := fun i j => by
  by_cases e : i = j <;> simp [e, h]
theorem one_le_Hv_mul_mS_mul_nS {v : Pl F} {z : Fin n} (hz : ∀ i, i ≤ z) {S : Sp n (Fv F v)} {p : ℕ} {q}
    (h1 : S.val.toBlocks₂₁ = diagonal (Pi.single z (p : Fv F v)))
    (h2 : S.val.toBlocks₂₂ = diagonal (Function.update 1 z q)) {u} (hu : UniT u) (b : Sym n (Fv F v))
    (hs : ‖q + p * b.1 z z‖ ≤ 1) : 1 ≤ LocalIwasawaHeight (S * (mS u * nS b)) := by
  obtain ⟨L, a1, a2, a3⟩ := bottom hz h1 h2 hu b
  refine one_le_Hv_of_integral_lower_blocks a1 a2 a3 (int_diag fun i => ?_) (int_diag fun i => ?_) <;> by_cases e : i = z
  · rw [e, Pi.single_eq_same]; exact IsUltrametricDist.norm_natCast_le_one _ _
  · simp [e]
  · rw [e, Function.update_self]; exact hs
  · simp [e]
theorem exp_sum_div_le_Hr_mul {z : Fin n} (hz : ∀ i, i ≤ z) {S : Sp n ℝ} {p q δ : ℝ} (hp : 0 < p)
    (h1 : S.val.toBlocks₂₁ = diagonal (Pi.single z p))
    (h2 : S.val.toBlocks₂₂ = diagonal (Function.update 1 z q)) {u} (hu : UniT u) (b : Sym n ℝ)
    (hs : |q + p * b.1 z z| ≤ δ) {d : GL (Fin n) ℝ} {τ : Fin n → ℝ} (e1 : d.val = diagonal fun i => Real.exp (τ i))
    (e2 : (d⁻¹).val = diagonal fun i => Real.exp (-τ i)) :
    Real.exp (∑ i, τ i) / (p * Real.exp (2 * τ z) + δ) ≤ RealIwasawaHeight (S * (mS u * nS b) * mS d) := by
  obtain ⟨L, a1, a2, a3⟩ := bottom hz h1 h2 hu b
  set g := S * (mS u * nS b)
  set s := q + p * b.1 z z
  have e : ((g * mS d).val * (g * mS d).valᵀ).toBlocks₂₂ = L * diagonal (fun i => Real.exp (-τ i) ^ 2 *
      Function.update (1 : Fin n → ℝ) z ((p * Real.exp (2 * τ z)) ^ 2 + s ^ 2) i) * Lᵀ := by
    rw [show (g * mS d).val = g.val * (mS d).val from rfl, ← fromBlocks_toBlocks g.val, siegelLevi_val, fromBlocks_multiply,
      fromBlocks_transpose, fromBlocks_multiply, toBlocks_fromBlocks₂₂, a2, a3, e1, e2]
    simp only [Matrix.mul_zero, add_zero, zero_add, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal, ← Matrix.mul_add, ← Matrix.add_mul, diagonal_add]
    congr 3
    funext i
    by_cases h : i = z
    · subst h
      simp only [Pi.single_eq_same, Function.update_self, two_mul, Real.exp_add, Real.exp_neg]
      field_simp
    · simp [h, sq]
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans hs
  rw [RealIwasawaHeight, e, det_mul, det_mul, det_transpose, a1, one_mul, mul_one, det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_update_of_mem (Finset.mem_univ z), Finset.prod_pow, ← Real.exp_sum, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Finset.sum_neg_distrib, Real.exp_neg, mul_inv, inv_inv, div_eq_mul_inv]
  simp only [Pi.one_apply, Finset.prod_const_one, mul_one]
  gcongr
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
  have : 0 ≤ p * Real.exp (2 * τ z) * δ := by positivity
  nlinarith
end EisensteinContinuation.C
end
end
