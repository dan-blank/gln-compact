import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclotomicCharacterNorm
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Teichmuller
import Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawPoints
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianEulerCharacteristicLeadingCoefficient
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.EllipticCurve.TateModule
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianKernelRank
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.LiftAlongSurjective
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.FinitePointsOfFinite
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GaloisRepresentations.TateModule.BasisAndProjectionSurjectiveTorsion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianExtensionFromGenericFibre
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicOfTensorPower
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.IsoInvariance
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SectionsRankOfVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.FiniteOfFiniteBySections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.OverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Schemes.InvertibleTensorSection
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Functoriality.SmallRank.Statements.SolubleTransfers.Statement
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianImageOfHomomorphism
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianSmoothOfCharZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianQuasiRetractionOntoProperSubgroup
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.SplitPlaces
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WithZero WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A
noncomputable section
namespace LocalCoefficients.Lift
variable {l : ℕ} [Fact l.Prime]
def rU (l : ℕ) [Fact l.Prime] : (Ol l)ˣ →* (kl l)ˣ := Units.map (IsLocalRing.residue (Ol l)).toMonoidHom
def B1 (l : ℕ) [Fact l.Prime] : Subgroup (Ql l)ˣ := (rU l).ker.map (uq l)
theorem B1_pow {x} (h : x ∈ B1 l) {n : ℕ} (hn : ¬ l ∣ n) (e : x ^ n = 1) : x = 1 := by
  obtain ⟨u, hu, rfl⟩ := h
  have e1 : IsLocalRing.residue (Ol l) (u : Ol l) = 1 := congrArg Units.val hu
  have e2 : (u : Ol l) ^ n = 1 := by
    simpa using congrArg Units.val (uq_injective (a₂ := 1) ((map_pow _ _ _).trans (e.trans (map_one _).symm)))
  have e3 := geom_sum_mul (u : Ol l) n
  rw [e2, sub_self, mul_eq_zero] at e3
  rcases e3 with e | e
  · have := congrArg (IsLocalRing.residue (Ol l)) e
    simp only [map_sum, map_pow, e1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, map_zero] at this
    rw [CharP.cast_eq_zero_iff (kl l) l] at this
    exact absurd this hn
  · rw [show u = 1 from Units.ext (sub_eq_zero.1 e), map_one]
section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {c : K →+* L} {S : Finset (HeightOneSpectrum (𝓞 K))}
lemma descend {σ : L ≃+* L} (e : σ.toRingHom.comp c = c) (cm : ∀ (φ : L →+* ℂ) x, ‖φ (σ x)‖ = ‖φ x‖)
    (nz : ∀ ζ : L, ζ ^ l = 1 → ζ = 1) {a u} {x : Lˣ} (u1 : ∀ w, evI w u ∈ CompletionUnits w)
    (h : io c a * u * principalIdele₄ L x = 1) : ∃ n : ℕ, ¬ l ∣ n ∧ σ (x ^ n) = x ^ n := by
  have sx : σ x ≠ 0 := by simp
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L (x / σ x) fun w' => by
    obtain ⟨w, F, -, a, b⟩ := desc_key e h w'
    rw [← val_alg, b, map_div₀, a, mem_completionUnits_iff_valued.1 (u1 _), mem_completionUnits_iff_valued.1 (u1 _), div_one]
  obtain ⟨n, n0, hn⟩ := Embeddings.pow_eq_one_of_norm_eq_one L ℂ (x := x / σ x) (hz ▸ z.isIntegral_coe)
    fun φ => by rw [map_div₀, norm_div, cm, div_self (by simp)]
  have f : 0 < orderOf (x / σ x : L) := (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, hn⟩).orderOf_pos
  refine ⟨orderOf (x / σ x : L), fun ⟨d, hd⟩ => ?_, ?_⟩
  · have d0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have := orderOf_dvd_of_pow_eq_one (nz ((x / σ x) ^ d) (by rw [← pow_mul, mul_comm, ← hd, pow_orderOf_eq_one]))
    rw [hd] at this
    have := Nat.le_of_dvd d0 this
    nlinarith [(Fact.out : l.Prime).two_le]
  · have := pow_orderOf_eq_one (x / σ x : L)
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ sx)] at this
    rw [map_pow, ← this]
theorem ext_mu {σ : L ≃+* L} (e : σ.toRingHom.comp c = c) (cm : ∀ (φ : L →+* ℂ) x, ‖φ (σ x)‖ = ‖φ x‖)
    (fx : ∀ x, σ x = x → ∃ y, c y = x) {η : IdeleGroup₄ K →* (Ql l)ˣ} (η0 : Continuous η) (η1 : ∀ y, η (principalIdele₄ K y) = 1)
    (η2 : ∀ x, η (x, 1) = 1) (η3 : ∀ v ∉ S, ∀ b ∈ CompletionUnits v, η (atF v b) = 1)
    (nz : ∀ ζ : L, ζ ^ l = 1 → ζ = 1) (η4 : ∀ a, η a ∈ B1 l)
    {Ψ : IdeleGroup₄ L →* (Ql l)ˣ} (Ψ0 : Continuous Ψ) (Ψ4 : ∀ a, Ψ a ∈ B1 l) (Ψ1 : ∀ a, (∀ w, und c w ∈ S → evI w a = 1) → Ψ a = 1)
    (Ψ2 : ∀ v ∈ S, ∀ z ∈ CompletionUnits v, Ψ (io c (atF v z)) = η (atF v z)) :
    ∃ μ : IdeleGroup₄ L →* (Ql l)ˣ, Continuous μ ∧ (∀ x, μ (principalIdele₄ L x) = 1) ∧ (∀ x, μ (x, 1) = 1) ∧
      (∀ a, μ (io c a) = η a) ∧ ∀ w, ∀ b ∈ CompletionUnits w, μ (atF w b) = Ψ (atF w b) := by
  let t : IdeleGroup₄ K := 1
  have t3 : ∀ v ∉ S, ∀ b ∈ PrincipalUnits₅ v (-od (evI v t)), η (atF v b) = 1 := fun v hv b hb => η3 v hv b (mem_completionUnits_iff_valued.2 hb.1)
  obtain ⟨μ, hμ⟩ := ext_hom (((io c).coprod (CongruenceUnitIdeles₃ c S t).subtype).coprod (principalIdele₄ L))
    ((η.coprod (Ψ.comp (CongruenceUnitIdeles₃ c S t).subtype)).comp (MonoidHom.fst _ _)) (by
      rintro ⟨⟨a, u, hu⟩, x⟩ h
      change io c a * u * principalIdele₄ L x = 1 at h
      change η a * Ψ u = 1
      obtain ⟨n, n1, n2⟩ := descend e cm nz (mem_congruenceUnitIdeles.1 hu).1 h
      refine B1_pow (mul_mem (η4 _) (Ψ4 _)) n1 ?_
      replace h := congrArg (· ^ n) h
      replace hu := pow_mem hu n
      simp only [mul_pow, one_pow, ← map_pow] at h n2 ⊢
      rw [← Units.val_pow_eq_pow_val] at n2
      generalize a ^ n = a, u ^ n = u, x ^ n = x at *
      obtain ⟨y, hy⟩ := fx _ n2
      obtain ⟨y, rfl⟩ : ∃ y : Kˣ, un c y = x :=
        ⟨Units.mk0 y (by rintro rfl; exact x.ne_zero (hy.symm.trans (map_zero c))), Units.ext hy⟩
      obtain ⟨u1, u2⟩ := mem_congruenceUnitIdeles.1 hu
      have q : η a = η (a * principalIdele₄ K y) := by rw [map_mul, η1, mul_one]
      have k : ∀ w, evI w (io c (a * principalIdele₄ K y)) = (evI w u)⁻¹ := fun w => by
        rw [map_mul, map_mul, ideleInclusion_principalIdele₂, eq_inv_iff_mul_eq_one, mul_right_comm, ← map_mul, ← map_mul, h, map_one]
      rw [q]
      generalize a * principalIdele₄ K y = a at k
      have ou : ∀ v, evI v a ∈ CompletionUnits v := fun v => by
        obtain ⟨w, hw⟩ := exists_place_above₅ c v
        obtain ⟨f, hf⟩ := hw.ex
        obtain ⟨n, n0, hn⟩ := exists_ord_map_eq_mul hw hf
        have := mem_completionUnits_iff_ord.1 (inv_mem (u1 w))
        rw [← k, ideleComponent_ideleInclusion₂ hw hf, hn] at this
        exact (mul_eq_zero.1 this).resolve_left n0.ne'
      rw [prod_formula η0 S (η2 _) fun v hv => t3 v hv _ (by
        obtain ⟨w, hw⟩ := exists_place_above₅ c v
        obtain ⟨f, hf⟩ := hw.ex
        have := inv_mem (u2 w (placeUnder_eq_of_liesOver₂ hw ▸ hv))
        rw [← k, ideleComponent_ideleInclusion₂ hw hf, ideleComponent_ideleInclusion₂ hw hf] at this
        exact mem_principalUnits_of_map_mem hw hf this), ← Finset.prod_congr rfl fun v hv => Ψ2 v hv _ (ou v), ← map_prod, ← map_prod,
        ← part_eq, ← map_mul]
      refine Ψ1 _ fun w hw => ?_
      obtain ⟨f, hf⟩ := (liesOver_placeBelow₂ c w).ex
      rw [map_mul, ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ c w) hf, ideleComponent_part₂, if_pos hw, ← ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ c w) hf, k, inv_mul_cancel])
  have m1 : ∀ u ∈ CongruenceUnitIdeles₃ c S t, μ u = Ψ u := fun u hu => by simpa using hμ ((1, ⟨u, hu⟩), 1)
  refine ⟨μ, continuous_of_continuousAt_one μ (Ψ0.continuousAt.congr (mem_of_superset congruenceUnitIdeles_mem_nhds_one fun u hu =>
    (m1 u hu).symm)), fun x => by simpa using hμ (1, x), fun x => ?_, fun a => by simpa using hμ ((a, 1), 1),
    fun w b hb => m1 _ (mem_congruenceUnitIdeles.2 ⟨fun u => ?_, fun u hu => ?_⟩)⟩
  · rw [m1 _ (mem_congruenceUnitIdeles.2 ⟨fun w => by simp [ideleComponent_infinite_eq_one₂], fun w _ => by simp [ideleComponent_infinite_eq_one₂]⟩), Ψ1 _ fun w _ => ideleComponent_infinite_eq_one₂ _ _]
  · by_cases h : u = w
    · subst h; rwa [(localIdele_spec _ _).self]
    · rw [(localIdele_spec _ _).ne h]; exact one_mem _
  · by_cases h : u = w
    · subst h
      rw [(localIdele_spec _ _).self, map_one, map_one]
      exact ⟨mem_completionUnits_iff_valued.1 hb, by simpa [od] using Valuation.map_sub_le _ (mem_completionUnits_iff_valued.1 hb).le (map_one _).le⟩
    · rw [(localIdele_spec _ _).ne h]; exact one_mem _
end
variable {K L : Fld} [NumberField K] [NumberField L] {le : K ≤ L} {σ : L ≃+* L}
theorem core2 [IsTotallyReal K] [IsTotallyComplex L] (q : Qd K L le σ) (hc : CFT) {I : Type} [Finite I]
    (P : I → Ideal Zb) (hP : ∀ i, (P i).IsMaximal) (χ : Gal K →* (Ql l)ˣ) (hχ : Continuous χ)
    (ev : ∀ v (c : Gal K), IsConjAt K v c → χ c = 1) (ψ : ∀ i, AutomorphyLiftingStatement.loc L (P i) →* (Ql l)ˣ)
    (hψ : ∀ i, Continuous (ψ i)) (h1 : ∀ i i', Same L (P i) (P i') → i = i')
    (_h2 : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ i, Same L (P i) Q)
    (h3 : ∀ i, ∀ s ∈ Gal K, ∃ i', Same L (P i') (s • P i))
    (h4 : ∀ i i', ∀ s ∈ Gal K, s ∉ Gal L → P i' = s • P i → ∀ (g : AutomorphyLiftingStatement.loc L (P i)) (g' : AutomorphyLiftingStatement.loc L (P i'))
      (g₀ : Gal K), (g : G) ∈ LocalInertiaGroup L (P i) → (g' : G) = s * g * s⁻¹ → (g₀ : G) = g → ψ i g * ψ i' g' = χ g₀)
    (h5 : ∀ i, LocalInertiaGroup K (P i) ≤ Gal L) (nz : NoZeta l L) (b1 : ∀ g, χ g ∈ B1 l) (b2 : ∀ i g, ψ i g ∈ B1 l)
    (un : ∀ Q : Ideal Zb, Q.IsMaximal → (∀ i, ¬ Same K (P i) Q) → ∀ g : Gal K, (g : G) ∈ Ine Q → χ g = 1) : ∃ θ : Gal L →* (Ql l)ˣ, Continuous θ ∧
      (∀ s ∈ Gal K, s ∉ Gal L → ∀ (g g' : Gal L) (g₀ : Gal K), (g' : G) = s * g * s⁻¹ → (g₀ : G) = g →
        θ g * θ g' = χ g₀) ∧
      (∀ i (g : Gal L) (g' : AutomorphyLiftingStatement.loc L (P i)), (g : G) ∈ LocalInertiaGroup L (P i) → (g' : G) = g → θ g = ψ i g') ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → (∀ i, ¬ Same K (P i) Q) → ∀ g : Gal L, (g : G) ∈ Ine Q → θ g = 1 := by
  have := q.isCMField_of_isTotallyComplex
  have := Fintype.ofFinite I
  let y : I → Pt := fun i => ⟨L, inferInstance, CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i), P i, hP i, rfl⟩
  let x : I → Pt := fun i => ⟨K, inferInstance, CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K (P i), P i, hP i, rfl⟩
  have ov : ∀ i, F.PlaceLiesOverAlong₂ (ic le) (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K (P i)) (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i)) := fun i => liesOver_inclusion_of_le (x := x i) (y := y i) ⟨le, rfl⟩
  choose lam l1 l2 using fun i => loc_lift hc (y i) (hψ i)
  let Ψ : IdeleGroup₄ L →* (Ql l)ˣ := ∏ i, (lam i).comp (evI (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i)))
  have Ψe : ∀ a, Ψ a = ∏ i, lam i (evI (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i)) a) := fun a => by simp [Ψ]
  have Ψa : ∀ i b, Ψ (atF (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i)) b) = lam i b := fun i b => by
    rw [Ψe, Finset.prod_eq_single i (fun j _ hj => ?_) (by simp), (localIdele_spec _ _).self]
    rw [(localIdele_spec _ _).ne fun e => hj (h1 _ _ (trans_primes L _ _ (congrArg (·.asIdeal) e))), map_one]
  obtain ⟨s, s1, s2⟩ := q.ex
  obtain ⟨η0, η1, η5, -⟩ := (hecke' hc weil).spec K _ χ hχ
  obtain ⟨μ, a1, a2, a3, a4, a5⟩ := ext_mu (S := Finset.univ.image fun i => CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K (P i)) q.comp q.cm q.fx
    η0 η1 (hecke_even hc.gr hχ ev) (fun v hv b hb => by
      obtain ⟨Q, a, o⟩ := exists_over K v
      obtain ⟨w, rfl⟩ := rec_surj hc ⟨K, inferInstance, v, Q, a, o⟩ b
      have hg : (w : G) ∈ LocalInertiaGroup K Q := (deg_eq_zero w.2).1 (neg_eq_zero.1 ((ord_weilReciprocityMap hc _ w).symm.trans hb))
      rw [loc_rec hc hχ, ext1_mem _ hg.2]
      exact un Q a (fun i s => hv (Finset.mem_image.2 ⟨i, Finset.mem_univ _, HeightOneSpectrum.ext
        ((Same.under s).trans o)⟩)) _ hg.1)
    (fun ζ h => Subtype.ext (nz ζ ζ.2 (congrArg Subtype.val h))) (fun a => by
      obtain ⟨g, hg⟩ := toAb_surj (globalArtinMap₂ K a)
      rw [η5 a g hg]; exact inv_mem (b1 g)) (Ψ := Ψ)
    ((continuous_finsetProd _ fun i _ => (l1 i).comp (continuous_ideleComponent₄ _)).congr fun a => (Ψe a).symm)
    (fun a => by
      rw [Ψe]
      exact prod_mem fun i _ => by
        obtain ⟨w, hw⟩ := rec_surj hc (y i) (evI _ a)
        rw [← hw, l2]; exact b2 _ _)
    (fun a ha => by
      rw [Ψe]
      exact Finset.prod_eq_one fun i _ => by
        rw [ha _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, (placeUnder_eq_of_liesOver₂ (ov i)).symm⟩), map_one])
    (fun v hv z hz => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨g₀, rfl⟩ := rec_surj hc (x i) z
      have hg : (g₀ : G) ∈ LocalInertiaGroup K (P i) := (deg_eq_zero g₀.2).1 (neg_eq_zero.1 ((ord_weilReciprocityMap hc (x i) g₀).symm.trans hz))
      have hg' : (g₀ : G) ∈ LocalInertiaGroup L (P i) := ⟨hg.1, h5 i hg⟩
      obtain ⟨i', r, r1, e⟩ := h3 i s s1
      have t1 := mul_mem (inv_mem (Gal_anti le r1)) s1
      have t2 : r⁻¹ * s ∉ Gal L := by rwa [mul_mem_cancel_left (inv_mem r1)]
      have t3 : P i' = (r⁻¹ * s) • P i := by rw [mul_smul, e, inv_smul_smul]
      obtain ⟨g', b1, b2⟩ := q.recL_eq_atF_mul_atF hc t1 t2 (hP := hP i) (hP' := hP i') (v := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K (P i))
        (w := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i)) (w' := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i')) (ho := rfl) (ho1 := rfl) (ho2 := rfl) t3
        ⟨g₀, localInertiaGroup_le_weilGroup hg'⟩ g₀ rfl
      refine (congrArg Ψ b2).trans ?_
      rw [map_mul, Ψa, Ψa]
      exact ((congrArg₂ _ (l2 i ⟨g₀, localInertiaGroup_le_weilGroup hg'⟩) (l2 i' g')).trans (h4 i i' _ t1 t2 t3
        (weilGroupInclusion (y i) ⟨g₀, localInertiaGroup_le_weilGroup hg'⟩) (weilGroupInclusion (y i') g') ⟨_, hg.2⟩ hg' b1 rfl)).trans
        ((loc_rec hc hχ _ (P i) (hP i) (x i).ov g₀).trans (ext1_mem _ hg.2)).symm)
  obtain ⟨θ, b1, rfl⟩ := gal_of_hecke hc μ a1 a2 a3
  refine ⟨θ, b1, fun s s1 s2 g g' g₀ e1 e2 => ?_, fun i g g' hg e => ?_, fun Q hQ n g hg => ?_⟩
  · let cj : Gal L →* Gal L := MonoidHom.mk' (fun g => ⟨_, conj_mem_gal_of_relIndex_two q.two le s1 g.2⟩) fun a b =>
      Subtype.ext (by simp [mul_assoc])
    let inc : Gal L →* Gal K := Subgroup.inclusion (Gal_anti le)
    have := eq_one_of_loc hc (ρ := θ * θ.comp cj * (χ.comp inc)⁻¹) ((b1.mul (b1.comp
      (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _))).mul
      (hχ.comp (continuous_subtype_val.subtype_mk _)).inv) (fun w Q hQ ho g hg => by
        have := max_smul hQ s
        obtain ⟨g', c1, c2⟩ := q.recL_eq_atF_mul_atF hc s1 s2 (hP := hQ) (hP' := this) (v := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K Q) (w := w)
          (w' := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (s • Q)) (ho := rfl) (ho1 := ho) (ho2 := rfl) rfl ⟨g, hg⟩ ⟨g, weilGroup_le_of_le le hg⟩ rfl
        have c3 := congrArg (hecke L θ) c2
        rw [a4, map_mul] at c3
        have d1 := (loc_rec hc hχ (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K Q) Q hQ rfl ⟨g, weilGroup_le_of_le le hg⟩).trans (ext1_mem _ (inc g).2)
        have d2 := (loc_rec hc b1 w Q hQ ho ⟨g, hg⟩).trans (ext1_mem _ g.2)
        have d3 := (loc_rec hc b1 (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (s • Q)) _ this rfl g').trans
          ((congrArg _ c1).trans (ext1_mem _ (cj g).2))
        exact mul_inv_eq_one.2 ((congrArg₂ _ d2 d3).symm.trans (c3.symm.trans d1))) g
    rw [show g' = cj g from Subtype.ext e1, show g₀ = inc g from Subtype.ext e2]
    exact mul_inv_eq_one.1 this
  · have := loc_rec hc b1 _ (P i) (hP i) (y i).ov ⟨g, localInertiaGroup_le_weilGroup hg⟩
    rw [a5 _ _
      ((ord_weilReciprocityMap hc (y i) _).trans (neg_eq_zero.2 ((deg_eq_zero (localInertiaGroup_le_weilGroup hg)).2 hg))), Ψa, ext1_coe] at this
    exact this.symm.trans ((l2 i _).trans (congrArg _ (Subtype.ext e.symm)))
  · have hg' : (g : G) ∈ LocalInertiaGroup L Q := ⟨hg, g.2⟩
    let z : Pt := ⟨L, inferInstance, CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L Q, Q, hQ, rfl⟩
    have := loc_rec hc b1 _ Q hQ z.ov ⟨g, localInertiaGroup_le_weilGroup hg'⟩
    rw [a5 _ _ ((ord_weilReciprocityMap hc z _).trans (neg_eq_zero.2 ((deg_eq_zero (localInertiaGroup_le_weilGroup hg')).2 hg'))), Ψe, ext1_coe] at this
    refine this.symm.trans (Finset.prod_eq_one fun i _ => ?_)
    rw [(localIdele_spec _ _).ne fun e => n i ?_, map_one]
    obtain ⟨r, r1, r2⟩ := trans_primes L _ _ (congrArg (·.asIdeal) e)
    exact ⟨r, Gal_anti le r1, r2⟩
end LocalCoefficients.Lift
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {ν μ : G → Ql l}
def G1 : Prop := ∀ (π : FC 1) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), π.π.IsRegularAlgebraic → ∃ ρ, IsGal0 π l ι ρ
theorem prod_zpow_embeddings_eq_finprod_local_embeddings (ι : Ql l ≃+* ℂ) (x : Pt) (b : x.Kˣ) (a : (x.k →+* ℂ) → ℤ) :
    ∏ τ : x.k →+* ℂ, (R.lAt (ι.symm.toRingHom.comp τ) (R.atF x.v b) : Ql l) ^ a τ =
      ∏ᶠ τ : ContinuousLocalEmbedding x l, τ.1 b ^ a (ι.toRingHom.comp (τ.1.comp (algebraMap x.k x.K))) := by
  have := Fintype.ofFinite (ContinuousLocalEmbedding x l)
  rw [finprod_eq_prod_of_fintype]
  refine (Fintype.prod_of_injective (fun τ : ContinuousLocalEmbedding x l => ι.toRingHom.comp (τ.1.comp (algebraMap x.k x.K)))
    (fun τ τ' h => LB.continuousLocalEmbedding_restrict_injective x (RingHom.ext fun z => ι.injective (DFunLike.congr_fun h z))) _ _
    (fun σ h => ?_) fun τ => ?_).symm
  · obtain ⟨w, τ, e⟩ := R.exists_ellAdicCharacterLocal (ι.symm.toRingHom.comp σ)
    rw [e.lAt, (R.localIdele_spec _ _).ne (by
      rintro rfl; exact h ⟨⟨τ, e.1⟩, by simp only [e.2]; ext; simp⟩), Units.val_one, map_one, _root_.one_zpow]
  · rw [R.ExtendsEmbeddingToCompletion.lAt (τ := τ.1) ⟨τ.2, by ext; simp⟩, (R.localIdele_spec _ _).self]
end LocalCoefficients.Lift
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La
open WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime] {F k : Fld} {H : Subgroup G} {a b : G → (Ol l)ˣ}
theorem plus_tr (p : Plus F k) : IsTotallyReal F := ⟨fun w => InfinitePlace.isReal_iff.2 (RingHom.ext fun x => by
  obtain ⟨φ, h⟩ := ext_emb w.embedding
  simpa [h] using ((p.2.2 x).1 x.2).2 φ)⟩
theorem plus_two (p : Plus F k) (cm : IsCMField k) : (Gal k).relIndex (Gal F) = 2 := by
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  rw [Subgroup.relIndex, Subgroup.index_eq_two_iff']
  refine ⟨⟨c, P.cx p hc⟩, fun b => ?_⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
  by_cases h : (b : G) ∈ Gal k
  · exact .inr ⟨h, fun e => P.complexConj_not_mem_gal_of_isCMField p cm hc ((mul_mem_cancel_right h).1 e)⟩
  · exact .inl ⟨P.idx p (P.cx p hc) b.2 (P.complexConj_not_mem_gal_of_isCMField p cm hc) h, h⟩
end LocalCoefficients.Lift
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La
open WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime] {F k k' : Fld} {H : Subgroup G} {a b : G → (Ol l)ˣ} {P : Ideal Zb}
theorem eq_r1 {A : Type} [CommRing A] (ρ : Rep 1 A) : ρ = TensorProductLifting.dg fun _ g => GeneralLinearGroup.det (ρ g) :=
  funext fun g => c1_ext (by simp [TensorProductLifting.diagonalCharacters_val₂])
theorem cris_up (h : PadicHodge.cris 1 l k P (r1 a)) (fd : FiniteDimensional ℚ k') (le : k ≤ k')
    (e : ∀ g ∈ loc k' P, b g = a g) : PadicHodge.cris 1 l k' P (r1 b) := by
  simpa using cris_conj (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) (a' := b) h 1 fd (fun g hg => by simpa using gal_anti le hg.2)
    (by simpa using e)
end LocalCoefficients.Lift
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La
open WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {ν : G → Ql l}
theorem hecke_eventually_eq_one_of_potentially_unramified (h : IsChr (Gal k) ν) (u : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ g ∈ Ine P ⊓ Gal k, g ∈ Gal N → ν g = 1) : ∀ᶠ a in 𝓝 1, hecke k (uH h) a = 1 := by
  have hc := ClassFieldsTheory.classFieldTheory_of_reciprocity
  have : ∀ v ∈ R.PlacesOverPrime₅ k l, ∃ m, 0 < m ∧ ∀ b ∈ F.CompletionUnits v, hecke k (uH h) (R.atF v b) ^ m = 1 := fun v hv => by
    obtain ⟨N, fN, e⟩ := u (ptV k v).P (ptV k v).max ((R.mem_over (ptV k v).ov).2 (R.mem_Sl.1 hv))
    obtain ⟨M, fM, le, nM⟩ := exists_normal N
    have : (Gal M).Normal := ⟨fun a ha g => nM g a ha⟩
    have : (Gal M).FiniteIndex := ⟨by rw [gal_index]; exact Module.finrank_pos.ne'⟩
    refine ⟨(Gal M).index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun b hb => ?_⟩
    obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj (ptV k v) b
    have i := mem_inertia_of_norm_recL_eq_one (ptV k v) (w := w) (by
      rw [SymplecticTransfer.norm_of_val _ (k := 0) ((F.mem_completionUnits_iff_valued.1 hb).trans (by simp))]; simp)
    rw [show hecke k _ (R.atF v (weilReciprocityMap (ptV k v) w)) = _ from R.loc_rec hc (continuous_uH _) v _ _ _ w,
      R.ext1_mem _ i.2, ← map_pow]
    exact Units.ext (e _ (pow_mem i _) (gal_anti le (Subgroup.pow_index_mem _ _)))
  choose! m m0 hm using this
  obtain ⟨c, c0, e⟩ := R.fin_unit hc (continuous_uH h)
  have hμ := ((hecke' hc weil).spec k _ _ (continuous_uH h)).1
  refine R.open_ker hμ ((WeilDeligneTheory.isOpen_idelesUnitOutside ∅).mem_nhds (one_mem _)) (c := 2 * (c * ∏ v ∈ R.PlacesOverPrime₅ k l, m v))
    (by have := Finset.prod_pos m0; positivity) fun a ha => ?_
  simpa using R.prod_formula (μ := hecke k (uH h) ^ (2 * (c * ∏ v ∈ R.PlacesOverPrime₅ k l, m v))) (hμ.pow _) ∅ (a := a) (by
      rw [MonoidHom.pow_apply, pow_mul, R.hecke_sq hc.gr k (continuous_uH h), one_pow]) fun v _ => by
    have hv := F.mem_completionUnits_iff_valued.2 (WeilDeligneTheory.mem_idelesUnitOutside₂.1 ha v (by simp))
    rw [MonoidHom.pow_apply]
    by_cases hl : v ∈ R.PlacesOverPrime₅ k l
    · obtain ⟨d, hd⟩ : m v ∣ 2 * (c * ∏ v ∈ R.PlacesOverPrime₅ k l, m v) := ((Finset.dvd_prod_of_mem m hl).mul_left _).mul_left _
      rw [hd, pow_mul, hm v hl _ hv, one_pow]
    · rw [mul_left_comm, pow_mul, e v (mt R.mem_Sl.2 hl) _ hv, one_pow]
end LocalCoefficients.Lift
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial IsDedekindDomain Topology
open EllipticTateModule (IsOpenKernelHom ez)
open WeilDeligneTheory WeilDeligneTheory.F
open scoped Classical Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace CMTypeCharacterWeights₂
variable {l : ℕ} [Fact l.Prime] {k : Fld}

lemma r1v (χ : G → (Ql l)ˣ) (g : G) : (WeilDeligneTheory.r1 χ g).val 0 0 = (χ g : Ql l) := by simp [WeilDeligneTheory.r1, TensorProductLifting.dg]

lemma hom1 {H : Subgroup G} {χ : G → (Ql l)ˣ} (h : IsHom H (WeilDeligneTheory.r1 χ)) : IsHom H χ := fun a ha b hb => Units.ext <| by
  have := congrArg (fun x : GL (Fin 1) (Ql l) => x.val 0 0) (h a ha b hb)
  simpa [WeilDeligneTheory.r1, TensorProductLifting.dg, Matrix.diagonal_mul_diagonal] using this

lemma continuousOn_character_of_rankOne {H : Subgroup G} {χ : G → (Ql l)ˣ} (h : ContinuousOn (fun g => (WeilDeligneTheory.r1 χ g).val) H) :
    ContinuousOn (fun g => (χ g : Ql l)) H := by
  simpa only [r1v] using continuousOn_pi.1 (continuousOn_pi.1 h 0) 0

lemma hom_one {H : Subgroup G} {χ : G → (Ql l)ˣ} (h : IsHom H χ) : χ 1 = 1 := by
  have := h 1 (one_mem _) 1 (one_mem _)
  simpa using this

lemma chp (χ : G → (Ql l)ˣ) (g : G) : (WeilDeligneTheory.r1 χ g).val.charpoly = X - C (χ g : Ql l) := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, r1v]

lemma nat_zpow {N : ℕ} (h : 1 < N) {a : ℤ} (e : (N : Ql l) ^ a = 1) : a = 0 := by
  have key : ∀ b : ℕ, (N : Ql l) ^ b = 1 → b = 0 := fun b hb => by
    have : N ^ b = 1 := by exact_mod_cast hb
    by_contra b0
    exact absurd this (Nat.one_lt_pow b0 h).ne'
  obtain ⟨b, rfl | rfl⟩ := a.eq_nat_or_neg
  · simpa using key b (by simpa using e)
  · have := key b (by simpa using e)
    simp [this]

lemma padicCyclotomic_pow (g : G) (n : ℕ) : ez l (g ^ n) = ez l g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact map_one (cyclotomicCharacter Qb l)
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact map_mul (cyclotomicCharacter Qb l) _ _

lemma isUnit_one_add_prime₂ : IsUnit (1 + (l : ℤ_[l])) := by
  by_contra h
  have h1 := (PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 h)
  have h2 : (l : ℤ_[l]) ∣ 1 := (dvd_add_left (dvd_refl _)).1 h1
  exact (PadicInt.prime_p (p := l)).not_isUnit (isUnit_of_dvd_one h2)

lemma ex_g (fd : FiniteDimensional ℚ k) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    ∃ g ∈ Ine P ⊓ Gal k, ∀ a : ℤ, eps l g ^ a = 1 → a = 0 := by
  obtain ⟨g, hg, e⟩ := EllipticTateModule.ine.2.1 l P hP hl isUnit_one_add_prime₂.unit
  have := finiteIndex_gal_of_finiteDimensional k
  refine ⟨g ^ (Gal k).index.factorial, ⟨pow_mem hg _, Subgroup.pow_mem_of_index_ne_zero_of_dvd
    Subgroup.FiniteIndex.index_ne_zero _ fun m _ _ => Nat.dvd_factorial ‹_› ‹_›⟩, fun a h => ?_⟩
  have v : eps l (g ^ (Gal k).index.factorial) = (((1 + l) ^ (Gal k).index.factorial : ℕ) : Ql l) := by
    show algebraMap ℚ_[l] (Ql l) ((ez l (g ^ (Gal k).index.factorial) : ℤ_[l]) : ℚ_[l]) = _
    rw [padicCyclotomic_pow, e]
    simp
  rw [v] at h
  exact nat_zpow (Nat.one_lt_pow (Nat.factorial_ne_zero _)
    (by have := (Fact.out : l.Prime).pos; omega)) h

theorem c2 (fd : FiniteDimensional ℚ k) {χ : G → (Ql l)ˣ} {m m' : Ideal Zb → ℤ} (h : HasInertiaType k χ m) (h' : HasInertiaType k χ m')
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : m P = m' P := by
  obtain ⟨g, hg, e⟩ := ex_g fd hP hl
  have a := (h P hP hl g hg).symm.trans (h' P hP hl g hg)
  have z : eps l g ≠ 0 := AutomorphicRepresentationsGL.eps_ne g
  have := e (m P - m' P) (by rw [zpow_sub₀ z, a, div_self (zpow_ne_zero _ z)])
  omega

lemma sl (g : G) : g • (l : Zb) = l := map_natCast (MulSemiringAction.toRingHom G Zb g) l

lemma l_smul {P : Ideal Zb} (hl : (l : Zb) ∈ P) (g : G) : (l : Zb) ∈ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, sl]; exact hl

theorem c3 (fd : FiniteDimensional ℚ k) {χ : G → (Ql l)ˣ} {m : Ideal Zb → ℤ} (hc : IsHom (Gal k) χ) (T : HasInertiaType k χ m)
    {g : G} (hg : g ∈ Gal k) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : m (g • P) = m P := by
  obtain ⟨h, hh, e⟩ := ex_g fd hP hl
  have i : g * h * g⁻¹ ∈ Ine (g • P) ⊓ Gal k :=
    ⟨mem_Ine_smul.2 (by simpa [mul_assoc] using hh.1), (Gal k).mul_mem ((Gal k).mul_mem hg hh.2) ((Gal k).inv_mem hg)⟩
  have a := T (g • P) (WeilDeligneTheory.max_smul g hP) (l_smul hl g) _ i
  have b := T P hP hl h hh
  have c : χ (g * h * g⁻¹) = χ h := by
    rw [hc _ ((Gal k).mul_mem hg hh.2) _ ((Gal k).inv_mem hg), hc _ hg _ hh.2, mul_comm (χ g), mul_assoc,
      ← hc _ hg _ ((Gal k).inv_mem hg), mul_inv_cancel, hom_one hc, mul_one]
  have d : eps l (g * h * g⁻¹) = eps l h := by simpa using GaloisComparison.eps_conj l g⁻¹ h
  rw [c, b, d] at a
  have z : eps l h ≠ 0 := AutomorphicRepresentationsGL.eps_ne h
  have := e (m (g • P) - m P) (by rw [zpow_sub₀ z, ← a, div_self (zpow_ne_zero _ z)])
  omega

theorem c4 {χ : G → (Ql l)ˣ} (hc : IsHom (Gal k) χ) (hO : InertiaEigenvaluesOneOrCyclotomic k (WeilDeligneTheory.r1 χ)) :
    ∃ m, HasInertiaType k χ m ∧ ∀ P, m P = 0 ∨ m P = 1 := by
  refine ⟨fun P => if ∀ g ∈ Ine P ⊓ Gal k, χ g = 1 then 0 else 1, fun P hP hl g hg => ?_,
    fun P => by dsimp only; split_ifs <;> simp⟩
  have o : ∀ g ∈ Ine P ⊓ Gal k, (χ g : Ql l) = 1 ∨ (χ g : Ql l) = eps l g := fun g hg =>
    hO P hP hl g hg _ (by rw [chp, roots_X_sub_C]; simp)
  dsimp only
  split_ifs with a
  · simp [a g hg]
  · push Not at a
    obtain ⟨b, hb, nb⟩ := a
    rw [zpow_one]
    rcases o g hg with e | e
    · have nb' : (χ b : Ql l) ≠ 1 := fun h => nb (Units.ext h)
      have eb := (o b hb).resolve_left nb'
      have m : (χ (g * b) : Ql l) = χ g * χ b := by rw [hc _ hg.2 _ hb.2]; rfl
      rcases o (g * b) (mul_mem hg hb) with x | x
      · rw [m, e, one_mul] at x
        exact absurd x nb'
      · rw [m, e, one_mul, eb, WeilDeligneTheory.R.eps_mul'] at x
        have := mul_right_cancel₀ (AutomorphicRepresentationsGL.eps_ne b) ((one_mul _).trans x)
        rw [e, ← this]
    · exact e

theorem fin1 (fd : FiniteDimensional ℚ k) {χ : G → (Ql l)ˣ} (hR : IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 χ)) (hT : HasInertiaType k χ 0) :
    IsOpenKernelHom (Gal k) χ := by
  have := EllipticTateModule.InertiaCyclotomicReciprocity.numberField_intermediateField k fd
  have hh := hom1 hR.hom
  have h : AutomorphicRepresentationsGL.IsChr (Gal k) (fun g => (χ g : Ql l)) :=
    ⟨fun a ha b hb => by simp [hh a ha b hb], by simp [hom_one hh], continuousOn_character_of_rankOne hR.cont⟩
  have e := LocalCoefficients.Lift.hecke_eventually_eq_one_of_potentially_unramified h fun P hP hl => ⟨k, fd, fun g hg _ => by simpa using hT P hP hl g hg⟩
  have hc := ClassFieldsTheory.classFieldTheory_of_reciprocity
  have cc := LocalCoefficients.Lift.continuous_uH h
  have sp := (hecke' hc weil).spec k _ _ cc
  have op : IsOpen ((hecke k (LocalCoefficients.Lift.uH h)).ker : Set (IdeleGroup₄ k)) := Subgroup.isOpen_of_mem_nhds _ e
  have fi : (hecke k (LocalCoefficients.Lift.uH h)).ker.FiniteIndex :=
    (ClassFieldsTheory.openSub k _ op).2.2.1 (by rintro _ ⟨a, rfl⟩; exact sp.2.1 a)
  have r0 := fi.index_ne_zero
  have pw : ∀ x, hecke k (LocalCoefficients.Lift.uH h) x ^ (hecke k (LocalCoefficients.Lift.uH h)).ker.index = 1 := fun x =>
    (map_pow _ _ _).symm.trans ((hecke k (LocalCoefficients.Lift.uH h)).ker.pow_index_mem x)
  generalize (hecke k (LocalCoefficients.Lift.uH h)).ker.index = r at r0 pw
  have fr : ∀ g : Gal k, LocalCoefficients.Lift.uH h g ^ r = 1 := WeilDeligneTheory.R.dense_frob (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (Fact.out : l.Prime)
    (Z := {g | LocalCoefficients.Lift.uH h g ^ r = 1}) (isClosed_eq (cc.pow r) continuous_const) fun P hP hl φ hφ => by
      obtain ⟨v, ho⟩ : ∃ v : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = v.asIdeal :=
        ⟨(ptP k inferInstance P hP).v, rfl⟩
      let x : Pt := ⟨k, inferInstance, v, P, hP, ho⟩
      have hw : (φ : G)⁻¹ ∈ WW k P := inv_mem (mem_weilGroup_of_isFrob hφ)
      have h1 : hecke k (LocalCoefficients.Lift.uH h) (WeilDeligneTheory.R.atF v (weilReciprocityMap x ⟨_, hw⟩)) = LocalCoefficients.Lift.uH h φ⁻¹ :=
        (WeilDeligneTheory.R.loc_rec hc cc v P hP ho ⟨_, hw⟩).trans (WeilDeligneTheory.R.ext1_coe _ φ⁻¹)
      show LocalCoefficients.Lift.uH h φ⁻¹ ^ r = 1
      rw [← h1, pw]
  refine ⟨hh, ?_⟩
  have fin : ({z : Ql l | z ^ r = 1}).Finite :=
    (nthRoots r (1 : Ql l)).toFinset.finite_toSet.subset fun z hz => by
      simpa [mem_nthRoots (Nat.pos_of_ne_zero r0)] using hz
  have cl : IsClosed ({z : Ql l | z ^ r = 1} \ {1}) := (fin.subset Set.sdiff_subset).isClosed
  have W : IsOpen {g : Gal k | (LocalCoefficients.Lift.uH h g : Ql l) ∈ ({z : Ql l | z ^ r = 1} \ {1})ᶜ} :=
    cl.isOpen_compl.preimage (Units.continuous_val.comp cc)
  have o : Subtype.val '' {g : Gal k | (LocalCoefficients.Lift.uH h g : Ql l) ∈ ({z : Ql l | z ^ r = 1} \ {1})ᶜ} ∈ 𝓝 (1 : G) :=
    ((isOpen_Gal k).isOpenMap_subtype_val _ W).mem_nhds ⟨1, by simp, rfl⟩
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 o
  refine ⟨N, hN, fun g hg => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hs hg.2
  exact Units.ext (by_contra fun ne => hx ⟨congrArg Units.val (fr x), ne⟩)

end CMTypeCharacterWeights₂
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField TensorProductLifting
open EllipticTateModule (IsOpenKernelHom ez IsQuadraticExtensionFld IsComplexConjugation₄)
open WeilDeligneTheory WeilDeligneTheory.A
open scoped Classical Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace CMTypeCharacterWeights₂
variable {l : ℕ} [Fact l.Prime] {F k : Fld} {m : Ideal Zb → ℤ}

def IsCMTypeAtPlaces (l : ℕ) [Fact l.Prime] (k : Fld) (m : Ideal Zb → ℤ) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
  (m P = 0 ∨ m P = 1) ∧ (∀ g ∈ Gal k, m (g • P) = m P) ∧ ∀ c, IsComplexConjugation₄ c → m P + m (c • P) = 1

lemma relfinrank_eq_two_of_quadratic (hQ : IsQuadraticExtensionFld F k) : F.relfinrank k = 2 := by
  have := hQ.fd
  obtain ⟨s, s1, s2⟩ := hQ.ne
  rw [(relfinrank_eq hQ.le).1, Subgroup.relIndex, Subgroup.index_eq_two_iff']
  refine ⟨⟨s, s1⟩, fun b => ?_⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
  by_cases h : (b : G) ∈ Gal k
  · exact .inr ⟨h, fun c => s2 ((Subgroup.mul_mem_cancel_right _ h).1 c)⟩
  · exact .inl ⟨hQ.two _ s1 _ b.2 s2 h, h⟩

lemma tc [NumberField k] (hc : ∀ c, IsComplexConjugation₄ c → c ∉ Gal k) : IsTotallyComplex k := ⟨fun w => by
  by_contra n
  obtain ⟨c, hc'⟩ := AutomorphicRepresentationsGL.exists_conjAt k w
  refine hc c ?_ (AutomorphicRepresentationsGL.conjAt_mem (InfinitePlace.not_isComplex_iff_isReal.1 n) hc')
  obtain ⟨φ, -, h⟩ := hc'
  exact ⟨φ, h⟩⟩

lemma cmType_smul_eq_one_sub (hF : TR F) (hQ : IsQuadraticExtensionFld F k) (hc : ∀ c, IsComplexConjugation₄ c → c ∉ Gal k) (hm : IsCMTypeAtPlaces l k m) {s : G} (hs : s ∈ Gal F)
    (hn : s ∉ Gal k) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : m (s • P) = 1 - m P := by
  obtain ⟨c, c1, c2, c3, -⟩ := EllipticTateModule.TeichmullerQuadraticTwisting.ex_s (l := l) hF
  have g : c * s ∈ Gal k := hQ.two _ c1 _ hs (hc c c2) hn
  have e : s = c * (c * s) := by rw [← mul_assoc, c3, one_mul]
  have h1 := (hm P hP hl).2.1 _ g
  have h2 := (hm ((c * s) • P) (WeilDeligneTheory.max_smul (c * s) hP) (l_smul hl (c * s))).2.2 c c2
  rw [← mul_smul, ← e, h1] at h2
  omega

lemma inertia_le_gal_of_isCMTypeAtPlaces (hF : TR F) (hQ : IsQuadraticExtensionFld F k) (hc : ∀ c, IsComplexConjugation₄ c → c ∉ Gal k) (hm : IsCMTypeAtPlaces l k m) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : LocalInertiaGroup F P ≤ Gal k := fun g hg => by
  by_contra n
  have e : g • P = P := Ine_le_Dec P hg.1
  have := cmType_smul_eq_one_sub hF hQ hc hm hg.2 n hP hl
  rw [e] at this
  omega

lemma coe_epsO_zpow (g : G) (n : ℤ) : (((integralCyclotomicCharacter₂ l g ^ n : (Ol l)ˣ) : Ol l) : Ql l) = eps l g ^ n := by
  rw [← coe_integralUnit_inclusion, map_zpow, Units.val_zpow_eq_zpow_val, coe_integralUnit_inclusion, coe_integralCyclotomicCharacter]

lemma eps_d (g : G) (n : ℤ) : eps l g ^ (-n) * (((integralCyclotomicCharacter₂ l g ^ n : (Ol l)ˣ) : Ol l) : Ql l) = 1 := by
  rw [coe_epsO_zpow, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (AutomorphicRepresentationsGL.eps_ne g))]

theorem exists_character_mul_conj_eq_cyclotomic (hF : TR F) (hQ : IsQuadraticExtensionFld F k) (hc : ∀ c, IsComplexConjugation₄ c → c ∉ Gal k) (hm : IsCMTypeAtPlaces l k m) :
    ∃ θ : G → (Ol l)ˣ, IsRep (Gal k) (r1 θ) ∧
      (∀ s ∈ Gal F, s ∉ Gal k → ∀ g ∈ Gal k, θ g * θ (s * g * s⁻¹) = integralCyclotomicCharacter₂ l g) ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∀ g ∈ Ine Q ⊓ Gal k, θ g = integralCyclotomicCharacter₂ l g ^ m Q := by
  have fd := hQ.fd
  have := EllipticTateModule.InertiaCyclotomicReciprocity.numberField_intermediateField k fd
  obtain ⟨T, t1, t2, t3⟩ := reps fd (fun P => P.IsMaximal ∧ (l : Zb) ∈ P) {l}
    (fun P h => ⟨h.1, fun o => o l (by simp) Fact.out h.2⟩)
  have hT : ∀ i : T, (i.1).IsMaximal ∧ (l : Zb) ∈ i.1 := fun i => t1 _ i.2
  have co : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ i : T, Same k i.1 Q := fun Q a b => by
    obtain ⟨P', h1, h2⟩ := t3 Q ⟨a, b⟩
    exact ⟨⟨P', h1⟩, h2⟩
  obtain ⟨θ, a1, a2, a3⟩ := WeilDeligneTheory.cmCharacterExistence_of_classFieldTheory ClassFieldsTheory.classFieldTheory_of_reciprocity l F k T (fun i => i.1) (integralCyclotomicCharacter₂ l) (fun i g => integralCyclotomicCharacter₂ l g ^ m i.1) hF hQ.le
    (relfinrank_eq_two_of_quadratic hQ) (tc hc) (fun i => (hT i).1) (fun i i' h => Subtype.ext (t2 _ i.2 _ i'.2 h)) co
    (fun i s _ => co _ (WeilDeligneTheory.max_smul _ (hT i).1) (l_smul (hT i).2 s))
    (isRep_rankOne_iff_isWeilCharacter.2 isWeilCharacter_integralCyclotomicCharacter) (fun i => isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_zpow isWeilCharacter_integralCyclotomicCharacter _))
    (fun i i' s hs hn e g _ => by
      have f := cmType_smul_eq_one_sub hF hQ hc hm hs hn (hT i).1 (hT i).2
      have e' : i'.1 = s • i.1 := e
      rw [← e'] at f
      have c : integralCyclotomicCharacter₂ l (s * g * s⁻¹) = integralCyclotomicCharacter₂ l g := by simp [map_mul]
      simp only [c, f]
      rw [← zpow_add]
      simp)
    (fun i hl j hj => (PadicHodge.local_admissibility_laws l).cris_dR _ _ _ ((EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter.character_crystalline_and_deRham (t := fun g => integralCyclotomicCharacter₂ l g ^ m i.1)
      (b := fun g => integralCyclotomicCharacter₂ l g ^ m i.1) (c := -m i.1) fd (hT i).1 hl (isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_zpow isWeilCharacter_integralCyclotomicCharacter _))
      (fun g => eps_d g _) fun _ _ => rfl).1.2 j hj))
    (fun i => inertia_le_gal_of_isCMTypeAtPlaces hF hQ hc hm (hT i).1 (hT i).2)
    (fun v v' c c' a b => Units.ext (Subtype.ext (by
      obtain ⟨φ, -, h⟩ := a
      obtain ⟨φ', -, h'⟩ := b
      rw [coe_integralCyclotomicCharacter, coe_integralCyclotomicCharacter, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation (c := c) ⟨φ, h⟩, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation (c := c') ⟨φ', h'⟩])))
  refine ⟨θ, a1, a2, fun Q hQ' hl g hg => ?_⟩
  obtain ⟨i, h, hh, rfl⟩ := co Q hQ' hl
  have j : h⁻¹ * g * h ∈ LocalInertiaGroup k i.1 := ⟨mem_Ine_smul.1 hg.1, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem hh) hg.2) hh⟩
  have b := a3 i _ j
  have c := hom_conj (isRep_rankOne_iff_isWeilCharacter.1 a1).1 hh hg.2
  have d : integralCyclotomicCharacter₂ l (h⁻¹ * g * h) = integralCyclotomicCharacter₂ l g := by simp [map_mul, mul_comm]
  rw [(hm _ (hT i).1 (hT i).2).2.1 h hh, ← c, b, d]

end CMTypeCharacterWeights₂
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial IsDedekindDomain Filter Topology
open EllipticTateModule (IsOpenKernelHom ez IsQuadraticExtensionFld IsComplexConjugation₄ normOfPlaceUnder)
open WeilDeligneTheory WeilDeligneTheory.A WeilDeligneTheory.F
open scoped Classical Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace CMTypeCharacterWeights₂
variable {l : ℕ} [Fact l.Prime] {F k : Fld} {m : Ideal Zb → ℤ}

lemma r1_one' {χ : G → (Ql l)ˣ} {g : G} (h : χ g = 1) : WeilDeligneTheory.r1 χ g = 1 :=
  Units.ext (by ext i j; simp [WeilDeligneTheory.r1, TensorProductLifting.dg, h, Matrix.one_apply])

theorem fin_ram [NumberField k] {ν : G → Ql l} (h : AutomorphicRepresentationsGL.IsChr (Gal k) ν) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal k, ν g = 1 := by
  have hc := ClassFieldsTheory.classFieldTheory_of_reciprocity
  have cc := LocalCoefficients.Lift.continuous_uH h
  obtain ⟨c, c0, e⟩ := WeilDeligneTheory.R.fin_unit hc cc
  have : NeZero c := ⟨c0.ne'⟩
  have f : ((rootsOfUnity c (Ql l) : Set (Ql l)ˣ) \ {1}).Finite :=
    Set.Finite.sdiff (inferInstanceAs (Finite (rootsOfUnity c (Ql l))))
  have h1 := eventually_comap.1 (WeilDeligneTheory.A.tendsto_localIdele_units_one (K := k).eventually
    ((f.isClosed.isOpen_compl.preimage ((hecke' hc weil).spec k _ _ cc).1).mem_nhds (x := 1) (by simp)))
  have hp : ∀ v : HeightOneSpectrum (𝓞 k), ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := fun v => by
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
    have := hP
    obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
    exact ⟨p, hp, e ▸ (CharactersWithLocalConditions.nat_mem_under k P p).2 hpP⟩
  choose p p1 p2 using hp
  refine ⟨insert l ((eventually_cofinite.1 h1).toFinset.image p), fun P hP off g hg => ?_⟩
  have lP : (l : Zb) ∉ P := off l (by simp) Fact.out
  let x : Pt := ptP k inferInstance P hP
  have hv : ¬ ¬ ∀ a : (Σ v : HeightOneSpectrum (𝓞 k), CompletionUnits v), a.1 = x.v → _ := fun hn =>
    off (p x.v) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 hn)))
      (p1 _) ((CharactersWithLocalConditions.nat_mem_under k P _).1 (x.ov ▸ p2 _))
  have m : g ∈ x.W := (weil.le x).1 hg
  have hb : weilReciprocityMap x ⟨g, m⟩ ∈ CompletionUnits x.v := mem_completionUnits_iff_valued.2 ((rec_val hc x _).trans (by
    rw [(deg_eq_zero m).2 hg]; rfl))
  have e1 := WeilDeligneTheory.R.loc_rec hc cc x.v P hP x.ov ⟨g, m⟩
  have e2 := e x.v (fun hl => lP ((WeilDeligneTheory.R.mem_over x.ov).2 hl)) _ hb
  have e3 := (not_not.1 hv) ⟨x.v, _, hb⟩ rfl
  have e4 : hecke k (LocalCoefficients.Lift.uH h) (WeilDeligneTheory.R.atF x.v (weilReciprocityMap x ⟨g, m⟩)) = 1 := by
    by_contra n
    exact e3 ⟨(mem_rootsOfUnity _ _).2 e2, n⟩
  have e5 : WeilDeligneTheory.R.ext1 (LocalCoefficients.Lift.uH h) g = 1 := e1.symm.trans e4
  rw [WeilDeligneTheory.R.ext1_mem _ hg.2] at e5
  exact congrArg Units.val e5

lemma deRham_of_inertia_eq_cyclotomic_zpow (fd : FiniteDimensional ℚ k) {θ : G → (Ol l)ˣ} (hr : IsRep (Gal k) (r1 θ))
    (ty : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∀ g ∈ Ine Q ⊓ Gal k, θ g = integralCyclotomicCharacter₂ l g ^ m Q) :
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ M, PadicHodge.deRhamWithHodgeTateWeights 1 l k P (PolarisedDeformation.c1 θ) M := fun P hP hl =>
  ⟨_, (EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter.character_crystalline_and_deRham (t := θ) (b := fun g => integralCyclotomicCharacter₂ l g ^ m P) (c := -m P) fd hP hl hr
    (fun g => eps_d g _) (ty P hP hl)).2⟩

lemma nrm [NumberField k] {θ : G → (Ol l)ˣ} (ι : Ql l ≃+* ℂ) (η : AutomorphicRepresentationsGL.Hecke k)
    (rc : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η fun g => ((θ g : Ol l) : Ql l)) {r : ℝ} (hr : ∀ x, ‖(η.χ x : ℂ)‖ = AutomorphicRepresentationsGL.abI x ^ r)
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {φ : G} (hφ : IsFrob k P φ) :
    ‖ι ((θ φ : Ol l) : Ql l)‖ = (GaloisComparison.qq k P : ℝ) ^ r := by
  have hc := ClassFieldsTheory.classFieldTheory_of_reciprocity
  let x : Pt := AutomorphicRepresentationsGL.ptk k P hP
  have w : φ ∈ x.W := mem_weilGroup_of_isFrob hφ
  let v : AdelicSymplecticBasics.Pl k := x.v
  let b : (AdelicSymplecticBasics.Fv k v)ˣ := weilReciprocityMap x ⟨φ, w⟩
  have e : ι ((θ φ : Ol l) : Ql l) = ((η.loc v b : ℂˣ) : ℂ) := rc.2 P hP hl ⟨φ, w⟩
  have hv : Valued.v (b : AdelicSymplecticBasics.Fv k v) = WithZero.exp (1 : ℤ) :=
    (rec_val hc x _).trans (congrArg _ (deg_frob hφ))
  have n1 := SymplecticTransfer.norm_of_val _ hv
  have q : GaloisComparison.qq k P = Ideal.absNorm v.asIdeal := (weil.phi x).2.2.2
  have q' : SymplecticTransfer.qv v = (GaloisComparison.qq k P : ℝ) := by rw [q]; rfl
  rw [e, AutomorphicRepresentationsGL.Hecke.loc_apply, hr, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, n1, zpow_one, q']

theorem wt_of (hQ : IsQuadraticExtensionFld F k) [NumberField k] {θ : G → (Ol l)ˣ} (hr : IsRep (Gal k) (r1 θ))
    (nm : ∀ s ∈ Gal F, s ∉ Gal k → ∀ g ∈ Gal k, θ g * θ (s * g * s⁻¹) = integralCyclotomicCharacter₂ l g)
    (ty : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∀ g ∈ Ine Q ⊓ Gal k, θ g = integralCyclotomicCharacter₂ l g ^ m Q) :
    IsPureOfWeight₅ 1 k (WeilDeligneTheory.r1 fun g => uq l (θ g)) := by
  refine ⟨{l}, fun P hP off φ hφ z hz ι => ?_⟩
  have fd : FiniteDimensional ℚ k := inferInstance
  have lP : (l : Zb) ∉ P := off l (by simp) Fact.out
  obtain ⟨η, a, ν, rc, -, -, -⟩ := PolarisedDeformation.quotientKrullDim.setup ι θ hr (deRham_of_inertia_eq_cyclotomic_zpow fd hr ty)
  obtain ⟨r, hr'⟩ := ((AutomorphicRepresentationsGL.heckeAbs k).2 η).1
  obtain ⟨s, s1, s2⟩ := hQ.ne
  have ts : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr s k k := fun g => ⟨fun h => EllipticTateModule.DihedralAuxiliaryChoice.conj_mem_gal_of_isQuadraticExtension hQ s s1 g h, fun h => by
    simpa [mul_assoc] using EllipticTateModule.DihedralAuxiliaryChoice.conj_mem_gal_of_isQuadraticExtension hQ s⁻¹ ((Gal F).inv_mem s1) _ h⟩
  have := hP
  have f' : IsFrob k (s • P) (s * φ * s⁻¹) := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.frob (P := P) ts).2 (by simpa [mul_assoc] using hφ)
  have lP' : (l : Zb) ∉ s • P := fun h => lP (by simpa [smul_smul] using l_smul h s⁻¹)
  have n1 := nrm ι η rc hr' hP lP hφ
  have n2 := nrm ι η rc hr' (WeilDeligneTheory.max_smul s hP) lP' f'
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.qq ts P] at n2
  have e1 : ((θ φ : Ol l) : Ql l) * ((θ (s * φ * s⁻¹) : Ol l) : Ql l) = eps l φ := by
    rw [← coe_integralCyclotomicCharacter, ← nm s s1 s2 φ hφ.1]; rfl
  have ep : eps l φ = (GaloisComparison.qq k P : Ql l) := by
    rw [WeilDeligneTheory.eps_W lP (mem_weilGroup_of_isFrob hφ), deg_frob hφ, zpow_one]
  have e2 : ‖ι ((θ φ : Ol l) : Ql l)‖ * ‖ι ((θ (s * φ * s⁻¹) : Ol l) : Ql l)‖ = (GaloisComparison.qq k P : ℝ) := by
    rw [← norm_mul, ← map_mul, e1, ep, map_natCast, Complex.norm_natCast]
  rw [n2] at e2
  rw [chp, roots_X_sub_C, Multiset.mem_singleton] at hz
  subst hz
  rw [pow_one]
  show ‖ι ((θ φ : Ol l) : Ql l)‖ = √(GaloisComparison.qq k P : ℝ)
  rw [← e2, n1, Real.sqrt_mul_self (Real.rpow_nonneg (by positivity) _)]

theorem psi1 : T.CMTypeCharacterExists := by
  rintro l _ k m ⟨F, hF, hQ, hc⟩ hm
  obtain ⟨θ, a1, a2, a3⟩ := exists_character_mul_conj_eq_cyclotomic hF hQ hc hm
  have := EllipticTateModule.InertiaCyclotomicReciprocity.numberField_intermediateField k hQ.fd
  have hθ := (isRep_rankOne_iff_isWeilCharacter.1 a1).1
  have ct := (isRep_rankOne_iff_isWeilCharacter.1 a1).2
  have one : θ 1 = 1 := by simpa using hθ 1 (one_mem _) 1 (one_mem _)
  have ch : AutomorphicRepresentationsGL.IsChr (Gal k) (fun g => ((θ g : Ol l) : Ql l)) :=
    ⟨fun a ha b hb => by simp [hθ a ha b hb], by simp [one], ct⟩
  obtain ⟨B, hB⟩ := fin_ram ch
  refine ⟨fun g => uq l (θ g), ⟨TensorProductLifting.isHom_diagonalCharacters_iff.2 fun _ a ha b hb => by simp [hθ a ha b hb], ?_, B, fun P hP off g hg => ?_⟩,
    fun P hP hl g hg => ?_, wt_of hQ a1 a2 a3⟩
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [r1v]
    exact ct
  · exact r1_one' (Units.ext (hB P hP off g hg))
  · show (uq l (θ g) : Ql l) = _
    rw [a3 P hP hl g hg]
    exact coe_epsO_zpow g _

end CMTypeCharacterWeights₂

end AbelianSurfaceModularity
end
end
noncomputable section
namespace AbelianSurfaceModularity

theorem unramifiedAtLFiniteOrder_holds : T.UnramifiedAtLFiniteOrder := fun _ _ _ _ fd => ⟨fun hR hT => CMTypeCharacterWeights₂.fin1 fd hR hT,
  fun _ _ h h' _ hP hl => CMTypeCharacterWeights₂.c2 fd h h' hP hl,
  fun hc _ T _ hg _ hP hl => CMTypeCharacterWeights₂.c3 fd hc T hg hP hl, fun hc hO => CMTypeCharacterWeights₂.c4 hc hO⟩

theorem psi : T.CMTypeCharacterExists := CMTypeCharacterWeights₂.psi1

end AbelianSurfaceModularity

end
