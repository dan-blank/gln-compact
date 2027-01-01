import Functoriality.SmallRank.AutomorphicForms.Ramanujan.ModelStatement
import Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.Statement
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.FormAndRepresentation
import Functoriality.SmallRank.AutomorphicForms.SatakeForm.Clauses
import Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedParameters
import Functoriality.SmallRank.PadicGroups.JacquetExponents.Bound
import Functoriality.SmallRank.AutomorphicForms.FieldTransport.NumberFieldModels
import Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Functoriality.SmallRank.Statements.Ramanujan.MatrixCoefficients
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.CasselmanCriterion
import Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GlobalStatement
section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open scoped Classical ComplexConjugate ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace RamanujanModelJacquetExponents
open RamanujanSelberg RamanujanSelberg.GlobalConverseIntegrability
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] {S C : Subgroup H} [S.Normal]
  [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
def IsSquareIntegrableOn (S : Subgroup H) [MeasurableSpace S] (c : H → ℂ) : Prop :=
  ∀ ν : Measure S, ν.IsHaarMeasure → MemLp (fun x => c x.1) 2 ν
theorem niceQ : Nice S (IsSquareIntegrableOn S) where
  zero := fun ν _ => MemLp.zero
  add := fun f f' h h' ν hν => (h ν hν).add (h' ν hν)
  smul := fun c f h ν hν => (h ν hν).const_mul c
  cg := fun f f' e h ν hν => by
    have : (fun x : S => f' x.1) = fun x => f x.1 := funext fun x => (e _ x.2).symm
    rw [this]; exact h ν hν
  left := fun s hs f h ν hν => (h ν hν).comp_measurePreserving (measurePreserving_mul_left ν ⟨s, hs⟩)
  conjugation₂ := fun g f h ν hν => by
    have := (h (ν.map (cjS S g)) ((cjS S g).isHaarMeasure_map ν)).comp_of_map (cjS S g).continuous.aemeasurable
    simpa only [Function.comp_def, conjInSubgroup_val] using this
theorem avQ (Co : IsOpen (C : Set H)) (Cc : IsCompact {x : S | x.1 ∈ C}) : IsStableUnderAverages S C (IsSquareIntegrableOn S) := by
  intro T _ _ _ _ _ τ _ α β a b hb f c h ν hν
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have p0 : (0 : ℝ) < 2 := by norm_num
  have q0 : ENNReal.ofReal 2 ≠ 0 := by simp
  have cF : Continuous fun z : S × T => f (α z.2 * z.1 * β z.2) := by fun_prop
  have h1 := (h ν hν).eLpNorm_lt_top
  rw [e2, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top q0 ENNReal.ofReal_ne_top (h ν hν).aestronglyMeasurable,
    ENNReal.toReal_ofReal p0.le] at h1
  rw [memLp_iff, e2]
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top q0 ENNReal.ofReal_ne_top
    cF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable).2 ?_
  rw [ENNReal.toReal_ofReal p0.le]
  have m : Measurable fun x : S => ‖f x.1‖ₑ ^ (2 : ℝ) := (c.comp continuous_subtype_val).measurable.enorm.pow_const 2
  calc _ ≤ ∫⁻ x, ∫⁻ t, ‖f (α t * x * β t)‖ₑ ^ (2 : ℝ) ∂τ ∂ν := lintegral_mono fun x => by
        have ms : AEStronglyMeasurable (fun t => f (α t * x * β t)) τ := Continuous.aestronglyMeasurable (by fun_prop)
        have l := eLpNorm_le_eLpNorm_of_exponent_le (μ := τ) (p := 1) (q := ENNReal.ofReal 2) (by simp)
          (f := fun t => f (α t * x * β t))
        rw [eLpNorm_one_eq_lintegral_enorm ms, eLpNorm_eq_lintegral_rpow_enorm_toReal q0 ENNReal.ofReal_ne_top ms,
          ENNReal.toReal_ofReal p0.le] at l
        have := ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans l) p0.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel p0.ne', ENNReal.rpow_one] at this
    _ = ∫⁻ t, ∫⁻ x, ‖f (α t * x * β t)‖ₑ ^ (2 : ℝ) ∂ν ∂τ :=
        lintegral_lintegral_swap (cF.measurable.enorm.pow_const 2).aemeasurable
    _ = ∫⁻ t, ∫⁻ x, ‖f x.1‖ₑ ^ (2 : ℝ) ∂ν ∂τ := lintegral_congr fun t =>
        ((right_inv Co Cc ν (β t) (hb t)).comp (measurePreserving_mul_left ν (α t))).lintegral_comp m
    _ < ⊤ := by simpa using h1
end gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem squareIntegrable_specialLinear_properties : Nice (SL n v) L2c ∧ IsStableUnderAverages (SL n v) (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) L2c :=
  ⟨niceQ, avQ (SymplecticTransfer.principalCongruenceSubgroupGL_zero (v := v) (ι := Fin n) ▸ SymplecticTransfer.principalCongruenceSubgroupGL_open 0) CoefficientDecayFromExponents.MatrixCoefficientDecay.ker_compact⟩
open SymplecticTransfer in
theorem exists_unitary_form_squareIntegrable_coeff (sm : StrongMultiplicityOneSatake) (n : ℕ) (ψ : G K n → ℂ) (π : Cusp K (Fin n)) (v : Pl K)
    (μ : Measure (G K n ⧸ RationalTimesCentre K n)) (hn : 0 < n) (h : IsCuspForm ψ) (hs : ∀ᶠ u in cofinite, Sat u ψ (satR π u))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure (G K n) _ μ] : ∃ B, IsInvariantInnerProduct₂ (π.loc v) B ∧
    ((L2c fun h => ∫ y, ψ (y.out⁻¹ * finitePlaceEmbedding v h) * star (ψ y.out⁻¹) ∂μ) → ∀ y y', L2c fun h => B ((π.loc v).π h y) y') := by
  have ha := (LocalHarmonicAnalysis.locAll.1 K n π v).2.1
  obtain ⟨w, hw, w0, o, hP⟩ := avg (v := v) (μ := μ) hn h
  have r1 : rt (finitePlaceEmbedding v 1) w = w := funext fun g => by simp [rt]
  let x : (sg v w).Y := ⟨w, Submodule.subset_span ⟨1, r1⟩⟩
  have m : ∀ a : (sg v w).Y, a.1 ∈ BoundedCuspidalRelatedSpace ψ v := fun a => W_le hw a.2
  let B : (sg v w).Y →ₗ[ℂ] (sg v w).Y →ₗ⋆[ℂ] ℂ := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun a b => QuotientInnerProduct μ a.1 b.1)
    (fun a a' b => B_add h (m a) (m a') (m b)) (fun c a b => B_smul c a.1 b.1)
    (fun a b b' => by
      rw [B_herm, B_herm a.1, B_herm a.1, ← map_add]; exact congrArg _ (B_add h (m b) (m b') (m a)))
    (fun c a b => by
      rw [B_herm, B_herm a.1, smul_eq_mul, ← map_mul]; exact congrArg _ (B_smul c b.1 a.1))
  have u : IsInvariantInnerProduct₂ (sg v w) B := ⟨fun g a b => B_inv h (m a) (m b) g, fun a b => B_herm _ _,
    fun a a0 => B_pos h (m a) fun e => a0 (Subtype.ext e)⟩
  have c : Cyc (sg v w) x := by
    refine Submodule.map_injective_of_injective (WW v w).subtype_injective ?_
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]; rfl
  have o' : IsOpen {g | (sg v w).π g x = x} :=
    (VectorStabilizer₇ (sg v w) x).isOpen_of_mem_nhds (mem_of_superset o fun k hk => Subtype.ext hk)
  obtain ⟨B', u', hB⟩ := main SL_closed hK (fun J hJ => mem_of_superset (hZ hn J hJ) (by
      rintro g ⟨z, h1, ⟨t, rfl⟩, h2⟩; exact ⟨_, h1, sc_center t, h2⟩)) u (fun e => w0 (congrArg Subtype.val e)) c o'
    (satakeLocalComponentProperties_holds K n π v).1 ha (lam sm hn h π hs hw w0 (smooth c o'))
  exact ⟨B', u', fun p => hB _ squareIntegrable_specialLinear_properties.1 (hP _ squareIntegrable_specialLinear_properties.2 p)⟩
end RamanujanModelJacquetExponents
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace RamanujanModelWithLevel
open RamanujanSelberg
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def ct (𝔫 : Ideal (𝓞 F)) (v : Pl F) : ℕ := (Associates.mk v.asIdeal).count (Associates.mk 𝔫).factors
end
end RamanujanModelWithLevel
end CyclicBaseChange
end
end
section
open NumberField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
theorem model : Model := fun F _ _ hF => by
  let i : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let s : F ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  have n2 : NumberField i.fieldRange := NumberField.of_ringEquiv F _ s
  have hT : TotallyRealFunctoriality.IsTotallyRealOrCM₂ i.fieldRange := by
    rcases hF with c | c
    · have := c
      exact Or.inl (.ofRingEquiv s)
    · have := c
      exact Or.inr (GT.Tr.cm_of s.symm)
  refine ⟨i.fieldRange, n2, s.symm, AutomorphicRepresentationsGL.plE s.symm, hT, fun c => ?_,
    fun v => (AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport s.symm v)).symm, fun f => ?_⟩
  · have := c
    exact .ofRingEquiv s
  obtain ⟨y, hn, hs, hi, hj, ht⟩ := FormCuspidalModel.dnG f
  obtain ⟨x, r, hx⟩ := FormCuspidalModel.rel s.symm y
  refine ⟨x, ⟨r.hn.trans hn, fun v a h => ?_, fun τ l h => (r.hinf τ).trans (hi τ l h), fun P v h => hx P v (hj P v h),
    fun T => ht (ClauseTransportFieldIso.temperedCondition_of_rel r ((b3 parU jacB).1 _ x T))⟩⟩
  obtain ⟨p, e⟩ := hs v a h
  exact ⟨(r.hsph v).2 p, (r.hsat v p).trans e⟩
end CyclicBaseChange
end
end
section
open NumberField MeasureTheory Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace RamanujanModelJacquetExponents
open RamanujanSelberg
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
theorem model2 : ForallTotallyRealOrCM fun F _ _ => ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k) (pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k), IsTotallyRealOrCM₂ k ∧
    ∀ f : Form F, ∃ (π₀ : Cusp F (Fin f.n)) (π : UC k), (∀ v a, Sat v f.φ a → satR π₀ v = a) ∧
      (∀ P v, JacquetExponentsSatisfy P (π₀.loc v) → JacquetExponentsSatisfy P (π.1.2.loc (pl v))) ∧ (TotallyRealAndCMFunctoriality.Tempered π → f.Tempered) := fun F _ _ hF => by
  let i : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let s : F ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  have n2 : NumberField i.fieldRange := NumberField.of_ringEquiv F _ s
  have hT : TotallyRealFunctoriality.IsTotallyRealOrCM₂ i.fieldRange := by
    rcases hF with c | c
    · have := c
      exact Or.inl (.ofRingEquiv s)
    · have := c
      exact Or.inr (GT.Tr.cm_of s.symm)
  refine ⟨i.fieldRange, n2, AutomorphicRepresentationsGL.plE s.symm, hT, fun f => ?_⟩
  obtain ⟨⟨⟨m, π₀⟩, h0, hu⟩, hn, hs, hi, hj, ht⟩ := FormCuspidalModel.dnG f
  obtain ⟨x, r, hx⟩ := FormCuspidalModel.rel s.symm ⟨⟨m, π₀⟩, h0, hu⟩
  obtain ⟨n, φ, pos, cusp⟩ := f
  simp only at hn
  subst hn
  exact ⟨π₀, x, fun v a h => (hs v a h).2, fun P v h => hx P v h, fun T => ht (ClauseTransportFieldIso.temperedCondition_of_rel r ((b3 parU jacB).1 _ x T))⟩
end RamanujanModelJacquetExponents
open RamanujanModelJacquetExponents
theorem ramanujanTemperedOfSquareIntegrableCoefficient_of_finite (p : TemperedOfCongruentAtFinitePlace) : RamanujanTemperedOfSquareIntegrableCoefficient := by
  rintro F _ _ h f hE ⟨v, μ, _, _, hL⟩
  obtain ⟨k, _, pl, tr, m⟩ := model2 F h
  obtain ⟨π₀, π, hs, hj, ht⟩ := m f
  obtain ⟨B, hB, hc⟩ := exists_unitary_form_squareIntegrable_coeff RamanujanSelberg.strongMultiplicityOneSatake_holds f.n f.φ π₀ v μ f.pos f.cusp (hE.mono fun u ⟨a, h⟩ => (hs u a h).symm ▸ h)
  have g := (RamanujanSelberg.satakeLocalComponentProperties_holds F f.n π₀ v).1
  have ad := (LocalHarmonicAnalysis.locAll.1 F f.n π₀ v).2.1
  exact ht (p k tr π ⟨pl v, jacS k π _ (hj _ v (js g ad hB (hc fun ν hν => hL ν hν)))⟩)
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace L
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open RamanujanModelWithLevel
theorem one_le_prod (s : Multiset ℂ) : 1 ≤ (s.map fun z => 3 + ‖z‖).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have : (1 : ℝ) ≤ 3 + ‖a‖ := by
      have := norm_nonneg a
      linarith
    exact one_le_mul_of_one_le_of_one_le this ih
theorem one_le_size {F : Type} [Field F] [NumberField F] {𝔫 : Ideal (𝓞 F)} (h : 𝔫 ≠ ⊥) (l : (F →+* ℂ) → Multiset ℂ) :
    1 ≤ size 𝔫 l := by
  have a : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have b : (1 : ℝ) ≤ Ideal.absNorm 𝔫 := by
    have : Ideal.absNorm 𝔫 ≠ 0 := fun e => h (Ideal.absNorm_eq_zero_iff.1 e)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have c : (1 : ℝ) ≤ ∏ τ, ((l τ).map fun z => 3 + ‖z‖).prod := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : F →+* ℂ => (1 : ℝ)) (fun _ _ => zero_le_one)
      (fun τ _ => one_le_prod (l τ))
    simpa using this
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) c
theorem mono {F : Type} [Field F] [NumberField F] {c c' : ℝ} {𝔫 : Ideal (𝓞 F)} {l : (F →+* ℂ) → Multiset ℂ}
    {a : RamanujanSelberg.Pl F → Multiset ℂ} (h : 𝔫 ≠ ⊥) (hc : c ≤ c') (z : NoZeroNear c' 𝔫 l a) : NoZeroNear c 𝔫 l a := by
  obtain ⟨L, d, e, n⟩ := z
  refine ⟨L, d, e, fun β hβ => n β ?_⟩
  have : c / Real.log (size 𝔫 l) ≤ c' / Real.log (size 𝔫 l) :=
    div_le_div_of_nonneg_right hc (Real.log_nonneg (one_le_size h l))
  linarith
end L
end CyclicBaseChange
end
end
