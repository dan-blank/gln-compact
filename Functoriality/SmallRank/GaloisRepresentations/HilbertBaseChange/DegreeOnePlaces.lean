import Functoriality.SmallRank.ModuliSpaces.IntegralModels.SplitPlaces
import Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.MaximumPrinciple
import Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Functoriality.SmallRank.GaloisRepresentations.Patching.BallsAndConductor
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
section
open scoped NumberField Classical Pointwise
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace UnitarySimilitudeShimura
namespace DegreeOnePlaces₂
open E

theorem split_of_dec {k E₀ : Fld} [NumberField k] [IsCMField k] (hb : Base k E₀) (P : Ideal Zb)
    [hP : P.IsMaximal] (hDec : Dec P ≤ Gal E₀) : SplitE E₀ (placeUnderMaximalIdeal₃ k P) := by
  obtain ⟨d, δ, hd7, hδE, hδ2⟩ := hb.two
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ)
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hcδ : c δ ≠ δ := fun e => by
    have h1 := hc δ
    rw [e] at h1
    have h2 : (φ δ) ^ 2 = -(d : ℂ) := by rw [← map_pow, hδ2]; simp
    have hr := Complex.conj_eq_iff_re.1 h1.symm
    rw [← hr] at h2
    have h3 := congrArg Complex.re h2
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h3
    have : (7 : ℝ) ≤ d := by exact_mod_cast (show 7 ≤ d by omega)
    nlinarith [sq_nonneg (φ δ).re]
  have hcE : c ∉ Gal E₀ := fun m => hcδ (CharactersWithLocalConditions.mem_Gal.1 m δ hδE)
  haveI : FiniteDimensional ℚ E₀ :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hb.le).toLinearMap
      (IntermediateField.inclusion hb.le).injective
  haveI : NumberField E₀ := CharactersWithLocalConditions.nf E₀
  have hne : ¬ (P.under (𝓞 E₀) ≤ (c⁻¹ • P).under (𝓞 E₀)) := by
    intro hle
    have heq := (Ideal.IsMaximal.under (𝓞 E₀) P).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle
    obtain ⟨x, hx, e⟩ := CharactersWithLocalConditions.trans_primes E₀ P (c⁻¹ • P) heq
    have h1 : x⁻¹ * c⁻¹ ∈ Dec P := by rw [CharactersWithLocalConditions.mem_Dec, mul_smul, e, inv_smul_smul]
    have h2 := mul_mem hx (hDec h1)
    rw [mul_inv_cancel_left] at h2
    exact hcE (by simpa using inv_mem h2)
  obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.1 hne
  obtain ⟨y, hy⟩ := CharactersWithLocalConditions.exists_alg (k := k) (algebraMap (𝓞 E₀) Zb x)
    (by rw [coe_alg]; exact hb.le (x : E₀).2)
  refine ⟨y, ?_, ?_, fun hmem => hx' ?_⟩
  · show algebraMap (𝓞 k) Zb y ∈ P
    rw [hy]; exact hx
  · rw [← coe_alg k y, hy, coe_alg]; exact (x : E₀).2
  · rw [mem_cPl] at hmem
    change algebraMap (𝓞 k) Zb (IsCMField.ringOfIntegersComplexConj k y) ∈ P at hmem
    have e1 : algebraMap (𝓞 k) Zb (IsCMField.ringOfIntegersComplexConj k y) = c • algebraMap (𝓞 k) Zb y := by
      apply RingOfIntegers.ext
      rw [CharactersWithLocalConditions.coe_smul, coe_alg, coe_alg, IsCMField.coe_ringOfIntegersComplexConj, cc_eq' hc]
    rw [e1, hy] at hmem
    show algebraMap (𝓞 E₀) Zb x ∈ c⁻¹ • P
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]; exact hmem

end DegreeOnePlaces₂

end UnitarySimilitudeShimura
end
end
section
open scoped Classical NumberField
open IsDedekindDomain NumberField Polynomial AutomorphyLiftingStatement DefiniteUnitaryGroup
open QuaternionJacquetLanglands (FormsOfLevel₃ pw)
open UnitarySimilitudeShimura (GLw KOs HeckeIndicator₂ HeckeDoubleCoset₂ EigV hk qw hpoly SplitE)
noncomputable section
namespace HilbertGaloisRepresentation.HeckeMaximumPrinciple

theorem hp_coeff {q : ℕ} {t : ℕ → ℂ} {a : Fin 2 → ℂ} (h : hpoly 2 q t = ∏ i, (X - C (a i))) :
    t 0 = 1 ∧ t 1 = a 0 + a 1 ∧ (q : ℂ) * t 2 = a 0 * a 1 := by
  have e : ∏ i, (X - C (a i)) = monomial 2 (1 : ℂ) + monomial 1 (-(a 0 + a 1)) + monomial 0 (a 0 * a 1) := by
    rw [Fin.prod_univ_two, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [map_one, map_neg, map_add, map_mul, pow_one, pow_zero, mul_one, one_mul]
    ring
  rw [e, hpoly] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h0 := congrArg (coeff · 0) h
  have h1 := congrArg (coeff · 1) h
  have h2 := congrArg (coeff · 2) h
  simp [coeff_monomial] at h0 h1 h2
  exact ⟨h2, by linear_combination -h1, by linear_combination h0⟩

variable {E : Type} [Field E] [NumberField E] {w : Pl E} {Γ : Type} [Group Γ] {f : Γ → ℂ} {i : GLw w 2 →* Γ}

theorem sum_translate_eq_of_hecke_T_one_eigen {t : ℂ} (h : hk (KOs w 2) ((UnitarySimilitudeShimura.rt Γ).comp i) (HeckeIndicator₂ w 2 1) f = t • f) (x : Γ) :
    ∑ δ ∈ TT w, f (x * i δ.out) = t * f x := by
  rw [UnitarySimilitudeShimura.LocalHeckeLift.heckeOperator_eq_finsum (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator 1), finsum_eq_sum_of_support_subset _ (s := TT w) (fun δ hδ => by
    simp only [Function.mem_support] at hδ
    by_contra h'
    exact hδ (by rw [show HeckeIndicator₂ w 2 1 δ.out = 0 from by
      by_contra e; exact h' (mem_TT.2 ((UnitarySimilitudeShimura.CC.mem_T_iff δ).1 e)), zero_smul]))] at h
  have := congrFun h x
  rw [Finset.sum_congr rfl (fun δ hδ => by
    rw [show HeckeIndicator₂ w 2 1 δ.out = 1 from Set.indicator_of_mem (mem_TT.1 hδ) _, one_smul])] at this
  rw [Finset.sum_apply] at this
  exact this

theorem apply_mul_zs_eq_of_hecke_T_two_eigen {t : ℂ} (hf : ∀ k ∈ KOs w 2, ∀ x, f (x * i k) = f x)
    (h : hk (KOs w 2) ((UnitarySimilitudeShimura.rt Γ).comp i) (HeckeIndicator₂ w 2 2) f = t • f) (x : Γ) :
    f (x * i (UnitarySimilitudeShimura.CC.zs w 2)) = t * f x := by
  set z := UnitarySimilitudeShimura.CC.zs w 2
  obtain ⟨k, hk', e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KOs w 2) z
  have hz : (z : GLw w 2 ⧸ KOs w 2).out ∈ HeckeDoubleCoset₂ w 2 2 := by
    rw [e]; exact UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right hk' (UnitarySimilitudeShimura.CC.diagUniformizer_mem_heckeDoubleCoset 2)
  rw [UnitarySimilitudeShimura.LocalHeckeLift.heckeOperator_eq_finsum (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator 2), finsum_eq_single _ (z : GLw w 2 ⧸ KOs w 2) (fun δ hδ => by
    rw [show HeckeIndicator₂ w 2 2 δ.out = 0 from by
      by_contra c
      obtain ⟨a, ha, b, hb, e'⟩ := UnitarySimilitudeShimura.CC.mem_Tset_iff_doubleCoset_dj.1 ((UnitarySimilitudeShimura.CC.mem_T_iff δ).1 c)
      refine hδ ?_
      have e2 : a * UnitarySimilitudeShimura.CC.dj w 2 2 * b = z * (a * b) := by
        rw [show UnitarySimilitudeShimura.CC.dj w 2 2 = z from rfl, ← UnitarySimilitudeShimura.CC.zs_mul_comm a, mul_assoc]
      rw [← QuotientGroup.out_eq' δ, e', e2]
      refine QuotientGroup.eq.2 ?_
      rw [show (z * (a * b))⁻¹ * z = (a * b)⁻¹ by group]
      exact inv_mem (mul_mem ha hb), zero_smul])] at h
  have := congrFun h x
  rw [show HeckeIndicator₂ w 2 2 (z : GLw w 2 ⧸ KOs w 2).out = 1 from Set.indicator_of_mem hz _, one_smul] at this
  show _ = _
  rw [← show f (x * i (z : GLw w 2 ⧸ KOs w 2).out) = f (x * i z) by
    rw [e, map_mul, ← mul_assoc, hf k hk']]
  exact this

theorem one_lt_q : 1 < qw w := by
  rw [← UnitarySimilitudeShimura.CC.card_residueField_eq]; exact Fintype.one_lt_card

open HilbertGaloisRepresentation.A

end HilbertGaloisRepresentation.HeckeMaximumPrinciple
end
end
section

open scoped Classical NumberField
open IsDedekindDomain NumberField Polynomial AutomorphyLiftingStatement UnitarySimilitudeShimura UnitarySimilitudeShimura.CC

noncomputable section
namespace RankTwoModularityLifting
namespace SplitDegreeOnePlaces
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : GLw w N →* Module.End ℂ V} {y : V}

theorem hecke_Tj_eq_sum_of_isReps (hy : y ∈ subgroupFixedVectors (KOs w N) ρ) {j : ℕ} {t : GLw w N} (ht : t ∈ HeckeDoubleCoset₂ w N j) {J : Finset (GLw w N)}
    (hJ : DefiniteUnitaryGroup.IsReps (KOs w N) t J) : UnitarySimilitudeShimura.hk (KOs w N) ρ (HeckeIndicator₂ w N j) y = ∑ x ∈ J, ρ x y := by
  have hJT : ∀ x ∈ J, x ∈ HeckeDoubleCoset₂ w N j := fun x hx => by
    obtain ⟨u, hu, v, hv, rfl⟩ := hJ.1 x hx; exact LocalHeckeLift.mul_mem_Tset_right hv (LocalHeckeLift.mul_mem_Tset_left hu ht)
  have inj : Set.InjOn (fun x : GLw w N => (x : GLw w N ⧸ KOs w N)) J := fun x hx x' hx' e => by
    obtain ⟨u, hu, v, hv, rfl⟩ := hJ.1 x' hx'
    have h2 : x⁻¹ * (u * t * v) ∈ KOs w N := QuotientGroup.eq.1 e
    exact (hJ.2 u hu v hv).unique ⟨hx, h2⟩ ⟨hx', by rw [inv_mul_cancel]; exact one_mem _⟩
  rw [LocalHeckeLift.heckeOperator_eq_finsum (LocalHeckeLift.heckeFunction_heckeIndicator j), finsum_eq_sum_of_support_subset
    (s := J.image (fun x : GLw w N => (x : GLw w N ⧸ KOs w N))) _ ?_, Finset.sum_image inj]
  · refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨c, hc, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KOs w N) x
    show HeckeIndicator₂ w N j (Quotient.out ((x : GLw w N) : GLw w N ⧸ KOs w N)) •
      ρ (Quotient.out ((x : GLw w N) : GLw w N ⧸ KOs w N)) y = _
    erw [e]
    rw [show HeckeIndicator₂ w N j (x * c) = 1 from Set.indicator_of_mem (LocalHeckeLift.mul_mem_Tset_right hc (hJT x hx)) _, one_smul]
    exact Hk.fix_mul hy x hc
  · intro δ hδ
    simp only [Function.mem_support] at hδ
    have hm : δ.out ∈ HeckeDoubleCoset₂ w N j := by
      by_contra h
      exact hδ (by rw [show HeckeIndicator₂ w N j δ.out = 0 from Set.indicator_of_notMem h _, zero_smul])
    obtain ⟨u, hu, v, hv, e⟩ := LocalHeckeLift.exists_eq_mul_mul_of_mem_Tset hm ht
    obtain ⟨x, ⟨hx, hx2⟩, -⟩ := hJ.2 u hu v hv
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, ?_⟩)
    rw [← QuotientGroup.out_eq' δ, e]
    exact QuotientGroup.eq.2 hx2
section two
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {w : TameTaylorWilesSystems.Pl K} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : GLw w 2 →* Module.End ℂ V} {y : V}

theorem diagonalPowerOnSet_firstS_mem_Tset {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} (h : TameTaylorWilesSystems.Unif ϖ) : TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1) ∈ HeckeDoubleCoset₂ w 2 1 := by
  refine ⟨1, (LocalHeckeLift.mem_kos _).1 (one_mem _), 1, (LocalHeckeLift.mem_kos _).1 (one_mem _), ϖ, h, ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, TameTaylorWilesSystems.firstS]

theorem hecke_diagonalPowerOnSet_eq_hecke_T_one (hy : y ∈ subgroupFixedVectors (KOs w 2) ρ) {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} (h : TameTaylorWilesSystems.Unif ϖ) :
    TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.Kx w 2) (TameTaylorWilesSystems.Kx w 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) y = UnitarySimilitudeShimura.hk (KOs w 2) ρ (HeckeIndicator₂ w 2 1) y := by
  obtain ⟨J, hJ, hs⟩ := TameTaylorWilesSystems.ParahoricBlocks.heckeOperator_eq_sum_representatives₃ (U := TameTaylorWilesSystems.Kx w 2) (g := TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) (t := TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) (k1 := 1) (k2 := 1)
    (TameTaylorWilesSystems.finIdx K w 2 _ _ _).1 (one_mem _) (one_mem _) (by simp)
  rw [hs ρ y, hecke_Tj_eq_sum_of_isReps hy (diagonalPowerOnSet_firstS_mem_Tset h) (by rwa [TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃, ← LocalHeckeLift.kos_eq] at hJ)]

theorem diagonalPowerOnSet_univ_eq_zu : TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif w) Finset.univ = HilbertGaloisRepresentation.IsRamificationPair.zu w := by
  refine Units.ext ?_
  ext a b
  fin_cases a <;> fin_cases b <;> simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, HilbertGaloisRepresentation.IsRamificationPair.zu, HilbertGaloisRepresentation.IsRamificationPair.un]

theorem eig_vals {α : Fin 2 → ℂ} (h : EigV w 2 ρ y α) (y0 : y ≠ 0) {a b : ℂ}
    (h1 : TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.Kx w 2) (TameTaylorWilesSystems.Kx w 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif w) (TameTaylorWilesSystems.firstS 2 1)) y = a • y)
    (h2 : (Ideal.absNorm w.asIdeal : ℂ) ^ (2 * (2 - 1) / 2) • ρ (TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif w) Finset.univ) y = b • y) :
    a = α 0 + α 1 ∧ b = α 0 * α 1 := by
  obtain ⟨hy, t, ht, hp⟩ := h
  obtain ⟨-, e1, e2⟩ := HilbertGaloisRepresentation.HeckeMaximumPrinciple.hp_coeff hp
  have un : TameTaylorWilesSystems.Unif (SymplecticTransfer.unif w) := HilbertGaloisRepresentation.IsRamificationPair.valuation_uniformizer_eq_exp_neg_one
  rw [hecke_diagonalPowerOnSet_eq_hecke_T_one hy un, ht 1 (by norm_num), e1] at h1
  rw [diagonalPowerOnSet_univ_eq_zu, ← HilbertGaloisRepresentation.IsRamificationPair.hecke_T_two_eq_apply_zu hy, ht 2 (by norm_num), smul_smul] at h2
  have q : (Ideal.absNorm w.asIdeal : ℂ) = (qw w : ℂ) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  refine ⟨(smul_left_injective ℂ y0 h1).symm, ?_⟩
  have e := smul_left_injective ℂ y0 h2
  rw [← e, ← e2, q]; norm_num
end two
end SplitDegreeOnePlaces
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open QuaternionJacquetLanglands (FormsOfLevel₃ IntegralUnitaryLevel pw)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)
open UnitarySimilitudeShimura (GLw KOs EigV subgroupFixedVectors SplitE Over)

noncomputable section
namespace RankTwoModularityLifting
namespace SplitDegreeOnePlaces
variable {d : CMQuaternionData}

lemma gd_of_conj_ne (hfd : PolarisedDeformation.Fd d.K) {w : TameTaylorWilesSystems.Pl d.K} (h : conjPlace d.K w ≠ w) : Gd (PolarisedDeformation.kp d.K) ∅ w := fun P o =>
  ⟨fun _ m => absurd m (Finset.notMem_empty _), ((TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict d.K hfd).2.2.2.2.1 w P o).2 h⟩

lemma ne_of (hfd : PolarisedDeformation.Fd d.K) {w : TameTaylorWilesSystems.Pl d.K} (h : Gd (PolarisedDeformation.kp d.K) ∅ w) : conjPlace d.K w ≠ w := by
  obtain ⟨P, o⟩ := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict d.K hfd).2.2.1 w
  exact ((TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict d.K hfd).2.2.2.2.1 w P o).1 (h P o).2

def PrincipalLevelOn (S : Finset (TameTaylorWilesSystems.Pl d.K)) : Subgroup d.Γ :=
  IntegralUnitaryLevel d.C ⊓ ⨅ w ∈ S, (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 2) 1).comap (pw d.C w)

lemma mem_principalLevelOn_iff {S : Finset (TameTaylorWilesSystems.Pl d.K)} {u : d.Γ} : u ∈ PrincipalLevelOn S ↔ u ∈ IntegralUnitaryLevel d.C ∧ ∀ w ∈ S, pw d.C w u ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 2) 1 := by
  simp [PrincipalLevelOn, Subgroup.mem_inf, Subgroup.mem_iInf]

lemma oc_Ul (kit : AdelicUnitaryGroupFacts d) (ho : IsOpen (IntegralUnitaryLevel d.C : Set d.Γ)) (hc : IsCompact (IntegralUnitaryLevel d.C : Set d.Γ)) {S : Finset (TameTaylorWilesSystems.Pl d.K)}
    (hS : ∀ w ∈ S, conjPlace d.K w ≠ w) : d.IsOpenCompactLevel (PrincipalLevelOn S) := by
  have := kit.top
  have e : (PrincipalLevelOn S : Set d.Γ) = (IntegralUnitaryLevel d.C : Set d.Γ) ∩ ⋂ w ∈ S, pw d.C w ⁻¹' (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 2) 1 : Set (GLw w 2)) := by
    ext u; simp [mem_principalLevelOn_iff]
  have op : IsOpen (PrincipalLevelOn S : Set d.Γ) := by
    rw [e]
    refine ho.inter (isOpen_biInter_finset fun w hw => ?_)
    obtain ⟨i, -, -, c, -⟩ := kit.inc w (hS w hw)
    exact S1.isOpen_principalCongruenceGL_one.preimage c
  exact ⟨op, hc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ op) fun u hu => (mem_principalLevelOn_iff.1 hu).1⟩

variable (𝒟 : RankTwoUnitaryDatum d.Q d.C)

lemma mem_SK_principalLevelOn_of_mem_SQ {S : Finset (TameTaylorWilesSystems.Pl d.K)} {b : TameTaylorWilesSystems.Pl d.K → Fin 2 → ℕ} {χ : ∀ w : TameTaylorWilesSystems.Pl d.K, Fin 2 → Fv w → ℂ}
    (adm : Adm (PolarisedDeformation.kp d.K) ∅ S b χ) {f : d.Γ → ℂ} (hf : f ∈ ParahoricCharacterForms 𝒟.D d.Δ S b χ) : f ∈ FormsOfLevel₃ d.Δ ℂ (PrincipalLevelOn S) := by
  refine ⟨hf.1, fun k hk x => ?_⟩
  obtain ⟨h1, h2⟩ := mem_principalLevelOn_iff.1 hk
  have kp := fun w (hw : w ∈ S) => S1.principalCongruence_le_parahoric_and_char_eq_one finIdx (b w) (χ w) (adm.1 w hw).2.2.2
  have hc : ∀ w ∈ S, 𝒟.D.p w k ∈ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w 2 1 := fun w hw => by rw [𝒟.hp]; exact S1.principalCongruenceGL_one_le (h2 w hw)
  have hl : k ∈ 𝒟.D.lev S b := by
    refine Subgroup.mem_inf.2 ⟨h1, ?_⟩
    simp only [Subgroup.mem_iInf]
    exact fun w hw => (kp w hw).1 (hc w hw)
  rw [hf.2 k hl x, Finset.prod_eq_one fun w hw => (kp w hw).2 _ (hc w hw), one_mul]

lemma at_of {S : Finset (TameTaylorWilesSystems.Pl d.K)} {w : TameTaylorWilesSystems.Pl d.K} (gw : Gd (PolarisedDeformation.kp d.K) ∅ w) (hS : ∀ w' ∈ S, Gd (PolarisedDeformation.kp d.K) ∅ w')
    (ap : ∀ w' ∈ S, Apart (PolarisedDeformation.kp d.K) w w') : d.At (PrincipalLevelOn S) (𝒟.D.i w) (KOs w 2) := by
  refine ⟨𝒟.hi w gw, fun u hu => ?_, fun k hk => mem_principalLevelOn_iff.2 ⟨𝒟.D.iU w gw k ?_, fun w' hw' => ?_⟩⟩
  · have := 𝒟.D.pU w gw u (mem_principalLevelOn_iff.1 hu).1
    rwa [𝒟.hp, UnitaryFormTowers.maximalCompact_eq_integralGL₃, ← UnitarySimilitudeShimura.LocalHeckeLift.kos_eq] at this
  · rwa [UnitaryFormTowers.maximalCompact_eq_integralGL₃, ← UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]
  · rw [← 𝒟.hp, 𝒟.D.po w w' gw (hS w' hw') (ap w' hw') k]; exact one_mem _

lemma fix_of {U : Subgroup d.Γ} {f : d.Γ → ℂ} (hf : f ∈ FormsOfLevel₃ d.Δ ℂ U) {w : TameTaylorWilesSystems.Pl d.K} {i : GLw w 2 →* d.Γ}
    (h : d.At U i (KOs w 2)) : f ∈ subgroupFixedVectors (KOs w 2) (d.ρ i) :=
  UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun k hk => funext fun x => hf.2 _ (h.2.2 k hk) x

lemma apart_of (hfd : PolarisedDeformation.Fd d.K) {l : ℕ} {P : Ideal Zb} {w w' : TameTaylorWilesSystems.Pl d.K} (o : Ov w P) (lP : (l : Zb) ∈ P)
    (h : ∀ P', Ov w' P' → (l : Zb) ∉ P') : Apart (PolarisedDeformation.kp d.K) w w' := fun P1 P2 o1 o2 hs => by
  obtain ⟨g, -, e⟩ := hs
  have nat := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict d.K hfd).2.2.2.2.2.1 l w
  have h1 : (l : Zb) ∈ P1 := (nat P1 o1).2 ((nat P o).1 lP)
  refine h P2 o2 ?_
  rw [e]
  have t := Ideal.smul_mem_pointwise_smul g (l : Zb) P1 h1
  rwa [show g • (l : Zb) = l from map_natCast (MulSemiringAction.toRingHom G Zb g) l] at t

lemma trace_eq_and_det_eq_of_iso {l : ℕ} [Fact l.Prime] {H : Subgroup G} {σ R : Rep 2 (Ql l)} (h : AutomorphyLiftingStatement.Iso H σ R) {g : G} (hg : g ∈ H) :
    (R g).val.trace = (σ g).val.trace ∧ (R g).val.det = (σ g).val.det := by
  obtain ⟨X, hX⟩ := h
  rw [hX g hg]
  simp only [Units.val_mul]
  exact ⟨Matrix.trace_units_conj X _, Matrix.det_units_conj X _⟩
end SplitDegreeOnePlaces

theorem crisOf : T.CrisOf := by
  intro hC hU d 𝒟 l _ ι x R σ kit hkl pc nd live l2 spl one rep irr iso hg P hP lP
  obtain ⟨S, b, χ, adm, away, occ⟩ := live
  obtain ⟨f, ⟨hfV, hfQ⟩, f0⟩ := (Submodule.ne_bot_iff _).1 occ
  obtain ⟨ho, hc, -⟩ := hU d.F d.K d.C d.Q hkl.alg d.two
  have hfd := hkl.fd
  have hSg : ∀ w ∈ S, Gd (PolarisedDeformation.kp d.K) ∅ w := fun w hw => (adm.1 w hw).1
  have hSK := SplitDegreeOnePlaces.mem_SK_principalLevelOn_of_mem_SQ 𝒟 adm hfQ
  have hα : ∀ w : TameTaylorWilesSystems.Pl d.K, ∃ a : Fin 2 → ℂ, ∀ _ : conjPlace d.K w ≠ w, ∀ g ∈ 𝒟.V x,
      g ∈ subgroupFixedVectors (KOs w 2) (d.ρ (𝒟.D.i w)) → EigV w 2 (d.ρ (𝒟.D.i w)) g a := fun w => by
    by_cases h : conjPlace d.K w ≠ w
    · obtain ⟨a, ha⟩ := kit.scal (𝒟.V x) w (𝒟.D.i w) pc h (𝒟.hi w (SplitDegreeOnePlaces.gd_of_conj_ne hfd h))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose α hα using hα
  have hi : ∀ {w : TameTaylorWilesSystems.Pl d.K} {i : GLw w 2 →* d.Γ}, SplitE d.E₀ w → d.At (SplitDegreeOnePlaces.PrincipalLevelOn S) i (KOs w 2) →
      i = 𝒟.D.i w := fun sp h => by
    have ne := HilbertGaloisRepresentation.AlgebraicFormAveraging.splitE_ne sp
    obtain ⟨i₀, -, -, -, -, u, -⟩ := kit.inc _ ne
    exact (u _ h.1).trans (u _ (𝒟.hi _ (SplitDegreeOnePlaces.gd_of_conj_ne hfd ne))).symm
  have eg : d.IsHeckeEigenform (SplitDegreeOnePlaces.PrincipalLevelOn S) f α := ⟨SplitDegreeOnePlaces.oc_Ul kit ho hc fun w hw => SplitDegreeOnePlaces.ne_of hfd (hSg w hw), hSK, f0,
    fun w i sp h => by
      obtain rfl := hi sp h
      exact hα w (HilbertGaloisRepresentation.AlgebraicFormAveraging.splitE_ne sp) f hfV (SplitDegreeOnePlaces.fix_of hSK h)⟩
  have : P.IsMaximal := hP
  have sE : SplitE d.E₀ (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ d.K P) := UnitarySimilitudeShimura.DegreeOnePlaces₂.split_of_dec (hP := hP) d.base P fun g hg =>
    CharactersWithLocalConditions.mem_Gal.2 fun y hy => CharactersWithLocalConditions.mem_Gal.1 (spl P hP lP hg) y (d.base.le hy)
  have gw := SplitDegreeOnePlaces.gd_of_conj_ne hfd (HilbertGaloisRepresentation.AlgebraicFormAveraging.splitE_ne sE)
  have oP : Ov (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ d.K P) P := ⟨hP, rfl⟩
  refine hC d l ι (SplitDegreeOnePlaces.PrincipalLevelOn S) f α ∅ σ l2 eg (nd f hfV f0) rep irr ?_ hg (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ d.K P) (𝒟.D.i _) ⟨P, hP, rfl⟩ sE
    (SplitDegreeOnePlaces.at_of 𝒟 gw hSg fun w' hw' => SplitDegreeOnePlaces.apart_of hfd oP lP (away w' hw')) lP
  intro w i v _ sp h lv φ fr
  obtain rfl := hi sp h
  have ne' := HilbertGaloisRepresentation.AlgebraicFormAveraging.splitE_ne sp
  have fx := SplitDegreeOnePlaces.fix_of hSK h
  have hI : f ∈ 𝒟.V x ⊓ Iso (tr 𝒟.D w) (Kx w 2) 1 := ⟨hfV, (IwahoriCharacters.mem_Iso _).2 fun u hu => by
    exact (UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 fx u (by rwa [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq, ← UnitaryFormTowers.maximalCompact_eq_integralGL₃])).trans (one_smul ℂ _).symm⟩
  obtain ⟨-, hs⟩ := one.sph w v.P (SplitDegreeOnePlaces.gd_of_conj_ne hfd ne') ⟨v.max, v.ov.symm⟩ lv ((Submodule.ne_bot_iff _).2 ⟨f, hI, f0⟩)
  obtain ⟨h1, h2⟩ := hs (SymplecticTransfer.unif w) φ HilbertGaloisRepresentation.IsRamificationPair.valuation_uniformizer_eq_exp_neg_one fr f hI
  obtain ⟨e1, e2⟩ := SplitDegreeOnePlaces.eig_vals (ρ := tr 𝒟.D w) (hα w ne' f hfV fx) f0 h1 h2
  obtain ⟨t1, t2⟩ := SplitDegreeOnePlaces.trace_eq_and_det_eq_of_iso iso (inv_mem fr.1)
  rw [← t1, ← t2]
  exact ⟨e1, e2⟩
end RankTwoModularityLifting
end
end
