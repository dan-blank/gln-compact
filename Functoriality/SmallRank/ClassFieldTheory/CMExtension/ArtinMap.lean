import Functoriality.SmallRank.ClassFieldTheory.CMExtension.HermitianIdeles
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.FrobeniusElements
import Functoriality.SmallRank.LFunctions.Hecke.FunctionalEquation
section
open scoped NumberField Classical Pointwise ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A Filter WithZero
open ClassFieldsTheory hiding Pl
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.CMClassFieldTheory
variable {K : Type} [Field K] [NumberField K] [IsCMField K]
lemma ex_delta : ∃ δ : K, δ ≠ 0 ∧ star δ = -δ := by
  by_contra! h
  refine IsCMField.complexConj_ne_one K (AlgEquiv.ext fun x => ?_)
  by_contra e
  exact h (star x - x) (sub_ne_zero.2 e) (by simp)
lemma eq_or_eq_star_of_eq_on_selfAdjoint {R : Type} [Field R] (f f' : K →+* R) (h : ∀ x, star x = x → f' x = f x) :
    (∀ x, f' x = f x) ∨ ∀ x, f' x = f (star x) := by
  obtain ⟨δ, d0, d⟩ := ex_delta (K := K)
  have dec : ∀ x : K, ∃ a b, star a = a ∧ star b = b ∧ x = a + b * δ := fun x =>
    ⟨(x + star x) / 2, (x - star x) / (2 * δ), by simp [add_comm], by
      simp only [star_div₀, star_sub, star_star, star_mul', d, star_ofNat]; field_simp; ring, by field_simp; ring⟩
  have := h (δ ^ 2) (by simp [d])
  rw [map_pow, map_pow, sq_eq_sq_iff_eq_or_eq_neg] at this
  refine this.imp (fun e x => ?_) fun e x => ?_ <;> obtain ⟨a, b, ha, hb, rfl⟩ := dec x <;>
    simp [h a ha, h b hb, e, ha, hb, d]
lemma emb_star (φ : K →+* ℂ) (x : K) : φ (star x) = conj (φ x) := IsCMField.complexEmbedding_complexConj K φ x
variable {k L : Fld} [NumberField k] [NumberField L]
structure IsCMFieldIdentification (L : Fld) (i : k →+* K) (j : K →+* Qb) : Prop where
  hj : ∀ a, j (i a) = a
  hL : ∀ z, z ∈ L ↔ ∃ x, j x = z
  hi : ∀ x, star x = x ↔ ∃ a, i a = x
variable {i : k →+* K} {j : K →+* Qb} (H : IsCMFieldIdentification L i j)
include H
lemma IsCMFieldIdentification.mem {g : G} : g ∈ Gal L ↔ ∀ x, g (j x) = j x := mem_Gal.trans
  ⟨fun h x => h _ ((H.hL _).2 ⟨x, rfl⟩), fun h z hz => by obtain ⟨x, rfl⟩ := (H.hL z).1 hz; exact h x⟩
lemma IsCMFieldIdentification.nd {g : G} (h : g ∈ Gal k) (h' : g ∉ Gal L) (x) : g (j x) = j (star x) :=
  (eq_or_eq_star_of_eq_on_selfAdjoint j (g.toRingEquiv.toRingHom.comp j) fun x hx => by
    obtain ⟨a, rfl⟩ := (H.hi x).1 hx
    change g (j _) = _
    rw [H.hj]; exact mem_Gal.1 h _ a.2).resolve_left (mt H.mem.2 h') x
lemma IsCMFieldIdentification.le : k ≤ L := fun a ha => (H.hL a).2 ⟨_, H.hj ⟨a, ha⟩⟩
def IsCMFieldIdentification.chi : Gal k →* ℤˣ := MonoidHom.mk' (fun g => if (g : G) ∈ Gal L then 1 else -1) fun a b => by
  rw [Subgroup.coe_mul]
  by_cases ha : (a : G) ∈ Gal L <;> by_cases hb : (b : G) ∈ Gal L
  · simp [ha, hb, mul_mem]
  · simp [ha, hb, Subgroup.mul_mem_cancel_left]
  · simp [ha, hb, Subgroup.mul_mem_cancel_right]
  · have : (a : G) * b ∈ Gal L := H.mem.2 fun x => by
      rw [AlgEquiv.mul_apply, H.nd b.2 hb, H.nd a.2 ha, star_star]
    simp [ha, hb, this]
lemma IsCMFieldIdentification.chi_one (g : Gal k) : H.chi g = 1 ↔ (g : G) ∈ Gal L := by
  change (if _ then _ else _) = _ ↔ _
  split_ifs with h <;> simp [h]
lemma IsCMFieldIdentification.ab : AbG k L := ⟨H.le, inferInstance, fun a ha b hb => by
  have := (H.chi_one (⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩ : Gal k)⁻¹ * (⟨b, hb⟩ : Gal k)⁻¹)).1 (by
    simp only [map_mul, map_inv]; rw [mul_comm (H.chi ⟨a, ha⟩)]; group)
  rwa [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv] at this⟩
lemma IsCMFieldIdentification.conj_ne {v c} (h : IsConjAt k v c) : c ∉ Gal L := fun e => by
  obtain ⟨φ, -, h⟩ := h
  obtain ⟨δ, d0, d⟩ := ex_delta (K := K)
  have := h (j δ)
  rw [H.mem.1 e, show φ (j δ) = φ.comp j δ from rfl, ← emb_star, d] at this
  exact d0 (self_eq_neg.1 ((φ.comp j).injective this))
omit H in
lemma ex_conjAt (w : InfinitePlace k) : ∃ c, IsConjAt k w c := by
  obtain ⟨φ, h⟩ := CharactersWithLocalConditions.exists_ext k w.embedding
  obtain ⟨σ, hc⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
  exact ⟨σ.symm, φ, by rw [show φ.comp (algebraMap k Qb) = w.embedding from RingHom.ext h, w.mk_embedding],
    fun x => RingHom.congr_fun hc x⟩
lemma IsCMFieldIdentification.real (φ : K →+* ℂ) : ComplexEmbedding.IsReal (φ.comp i) :=
  ComplexEmbedding.isReal_iff.2 (RingHom.ext fun a => (emb_star φ _).symm.trans
    (congrArg φ ((H.hi _).2 ⟨a, rfl⟩)))
lemma IsCMFieldIdentification.rho : ∃ ρ : InfinitePlace K ≃ {v : InfinitePlace k // v.IsReal}, ∀ (φ : K →+* ℂ) a,
    (φ (i a)).re = InfinitePlace.embedding_of_isReal (ρ (.mk φ)).2 a := by
  let _ := i.toAlgebra
  have : IsScalarTower ℚ k K := .of_algebraMap_eq fun q => by simp
  have : Algebra.IsAlgebraic k K := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  refine ⟨Equiv.ofBijective (fun W => ⟨W.comap i, ⟨_, H.real W.embedding, by
    rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]⟩⟩) ⟨?_, fun v => ?_⟩, fun φ a => ?_⟩
  · rintro ⟨_, φ, rfl⟩ ⟨_, ψ, rfl⟩ e
    have e' : InfinitePlace.mk (φ.comp i) = .mk (ψ.comp i) := congrArg Subtype.val e
    have e2 : φ.comp i = ψ.comp i := by
      rw [← InfinitePlace.embedding_mk_eq_of_isReal (H.real φ), e', InfinitePlace.embedding_mk_eq_of_isReal (H.real ψ)]
    refine InfinitePlace.mk_eq_iff.2 ((eq_or_eq_star_of_eq_on_selfAdjoint φ ψ fun x hx => ?_).imp (fun h => (RingHom.ext h).symm)
      fun h => RingHom.ext fun x => ((h x).trans (emb_star φ x)).symm)
    obtain ⟨a, rfl⟩ := (H.hi x).1 hx
    exact (RingHom.congr_fun e2 a).symm
  · obtain ⟨W, h⟩ := InfinitePlace.comap_surjective (K := K) v.1
    exact ⟨W, Subtype.ext h⟩
  · rw [← Complex.ofReal_re (InfinitePlace.embedding_of_isReal _ a), InfinitePlace.embedding_of_isReal_apply]
    exact congrArg Complex.re (RingHom.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal (H.real φ)) a).symm
variable {v : Pl k} {u u' : Pl K} {P : Ideal Zb}
lemma IsCMFieldIdentification.uniq (h : PlaceLiesOverAlong₂ i v u) (h' : PlaceLiesOverAlong₂ i v u') (hu : conjPlace K u = u) : u' = u := by
  refine HeightOneSpectrum.ext (u'.isMaximal.eq_of_le u.isPrime.ne_top fun x hx => ?_)
  let σ := IsCMField.ringOfIntegersComplexConj K
  obtain ⟨a, ha⟩ := (H.hi (x * star (x : K))).1 (by simp [mul_comm])
  have ia : IsIntegral ℤ a := (isIntegral_algHom_iff i.toIntAlgHom i.injective).1 (by
    change IsIntegral ℤ (i a); rw [ha]; exact (x * σ x).2)
  obtain ⟨a', e⟩ : ∃ a' : 𝓞 k, RingOfIntegers.mapRingHom i a' = x * σ x := ⟨⟨a, ia⟩, RingOfIntegers.ext ha⟩
  have : a' ∈ v.asIdeal := by rw [← h', Ideal.mem_comap, e]; exact Ideal.mul_mem_right _ _ hx
  rw [← h, Ideal.mem_comap, e] at this
  exact (u.isPrime.mem_or_mem this).elim id fun t => hu ▸ t
lemma IsCMFieldIdentification.ex_u [P.IsMaximal] (h : P.under (𝓞 k) = v.asIdeal) :
    ∃ u : Pl K, P.comap (RingOfIntegers.mapRingHom j) = u.asIdeal ∧ PlaceLiesOverAlong₂ i v u := by
  have e : (P.comap (RingOfIntegers.mapRingHom j)).comap (RingOfIntegers.mapRingHom i) = v.asIdeal := by
    rw [← h, Ideal.comap_comap]
    exact congrArg (Ideal.comap · P) (RingHom.ext fun a => RingOfIntegers.ext (H.hj a))
  refine ⟨⟨P.comap (RingOfIntegers.mapRingHom j), inferInstance, fun z => v.ne_bot ?_⟩, rfl, e⟩
  rw [← e, z, Ideal.comap_bot_of_injective]
  exact fun _ _ e => RingOfIntegers.ext (i.injective (congrArg (fun t : 𝓞 K => (t : K)) e))
lemma IsCMFieldIdentification.ndZ {g : G} (h : g ∈ Gal k) (h' : g ∉ Gal L) (x) : g • RingOfIntegers.mapRingHom j x =
    RingOfIntegers.mapRingHom j (IsCMField.ringOfIntegersComplexConj K x) := RingOfIntegers.ext (H.nd h h' x)
variable (hP : P.comap (RingOfIntegers.mapRingHom j) = u.asIdeal)
include hP
lemma IsCMFieldIdentification.fix {g : G} (h : g ∈ Gal k) (h' : g ∉ Gal L) (d : g ∈ Dec P) : conjPlace K u = u := by
  ext x
  change IsCMField.ringOfIntegersComplexConj K x ∈ u.asIdeal ↔ _
  rw [← hP, Ideal.mem_comap, Ideal.mem_comap, ← H.ndZ h h', smul_mem_iff_of_Dec d]
lemma IsCMFieldIdentification.ine (hU : Unr K) {g : G} (h : g ∈ Gal k) (d : g ∈ Ine P) : g ∈ Gal L := by
  by_contra h'
  obtain ⟨b, hb⟩ := hU u (H.fix hP h h' (Ine_le_Dec P d))
  have := mem_Ine.1 d (RingOfIntegers.mapRingHom j b)
  rw [H.ndZ h h', ← map_sub, ← Ideal.mem_comap, hP, ← u.valuation_lt_one_iff_mem (K := K)] at this
  exact this.ne hb
lemma IsCMFieldIdentification.dec [P.IsMaximal] (hu : conjPlace K u = u) : ∃ g ∈ AutomorphyLiftingStatement.loc k P, g ∉ Gal L := by
  obtain ⟨ρ, -⟩ := H.rho
  obtain ⟨c, hc⟩ := ex_conjAt (ρ (Classical.arbitrary _)).1
  have c1 := WeilDeligneTheory.B.conj_mem (ρ _).2 hc
  have c2 := H.conj_ne hc
  obtain ⟨g, hg, e⟩ := trans_primes L P (c⁻¹ • P) (Ideal.ext fun a => by
    obtain ⟨x, hx⟩ := (H.hL _).1 a.1.2
    have ix : IsIntegral ℤ x := (isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (by
      change IsIntegral ℤ (j x); rw [hx]; exact (algebraMap (𝓞 L) Zb a).2)
    obtain ⟨x', e⟩ : ∃ x' : 𝓞 K, algebraMap (𝓞 L) Zb a = RingOfIntegers.mapRingHom j x' :=
      ⟨⟨x, ix⟩, RingOfIntegers.ext hx.symm⟩
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, e, H.ndZ c1 c2,
      ← Ideal.mem_comap, ← Ideal.mem_comap, hP]
    conv_lhs => rw [← hu]
    rfl)
  exact ⟨c * g, ⟨mem_Dec.2 (by rw [mul_smul, ← e, smul_inv_smul]), mul_mem c1 (Gal_anti H.le hg)⟩,
    fun m => c2 ((Subgroup.mul_mem_cancel_right _ hg).1 m)⟩
omit hP
lemma IsCMFieldIdentification.art (hU : Unr K) : ∃ ω : IdeleGroup₄ k →* ℤˣ, IsOpenKernelHeckeCharacter₃ ω ∧
    (∀ v, ∃ d : ℤˣ, (∀ a, ω (atI v a) = d ^ od a) ∧ (d ≠ 1 ↔ ∃ u, PlaceLiesOverAlong₂ i v u ∧ conjPlace K u = u)) ∧
    (∀ v, ω (atR v (-1)) = -1) ∧ ∀ a, ω a = 1 → ∃ t b, a = principalIdele₄ k t * b ∧
      (∀ v, ω (atI v (evI v b)) = 1) ∧ ∀ v, 0 < (b.1.1 v : ℝ) := by
  have Y := ClassFieldsTheory.S.hy firstInequality_holds heckeFunctionalEquation_holds₃
  obtain ⟨ω, h1, h2, -⟩ := recip' k L H.ab _ H.chi H.chi_one
  have lg := fun v => Y.lg (ptV k v) (S.up (ptV k v) H.ab) (S.up_le H.ab) H.ab _ H.chi ω H.chi_one h1
  refine ⟨ω, h1.1, fun v => ?_, fun v => ?_, fun a ha => ?_⟩
  · let x := ptV k v
    have := x.max
    obtain ⟨φ, hφ⟩ := ex_frob k x.P
    obtain ⟨u, hu, o⟩ := H.ex_u x.ov
    have e := h1.2 v x.P x.max x.ov (fun g hg => (H.chi_one g).2 (H.ine hu hU g.2 hg)) ⟨φ, hφ.1⟩ hφ
    refine ⟨_, e, fun n => ⟨u, o, H.fix hu hφ.1 (mt (H.chi_one ⟨φ, hφ.1⟩).2 n) (frob_Dec hφ)⟩,
      fun ⟨u', o', f⟩ n => ?_⟩
    obtain rfl := H.uniq o' o f
    obtain ⟨g, g1, g2⟩ := H.dec hu f
    obtain ⟨b, hb⟩ := ((lg v).2 _).2 ⟨⟨g, g1.2⟩, g1, rfl⟩
    exact g2 ((H.chi_one ⟨g, g1.2⟩).1 (hb.symm.trans ((e b).trans (by rw [n, one_zpow]))))
  · obtain ⟨c, hc⟩ := ex_conjAt v.1
    rw [Y.rg k L H.ab _ H.chi ω H.chi_one h1 v ⟨c, WeilDeligneTheory.B.conj_mem v.2 hc⟩ hc]
    exact if_neg (H.conj_ne hc)
  · obtain ⟨t, b, hb, e⟩ := ((Y.ng k L inferInstance ⟨H.le, fun g hg h hh => by
      have := mul_mem (H.ab.2.2 g hg h (Gal_anti H.le hh)) hh
      rwa [inv_mul_cancel_right] at this⟩).2 a).1 (h2 ▸ ha)
    refine ⟨t, b, e, fun v => ((lg v).1 _).2 (hb.1 v _ _ _ _ (S.up_le H.ab) rfl), fun v => ?_⟩
    obtain ⟨c, hc⟩ := ex_conjAt v.1
    exact hb.2 v c hc (H.conj_ne hc)
lemma IsCMFieldIdentification.val (hU : Unr K) (h : PlaceLiesOverAlong₂ i v u) (hu : conjPlace K u = u) (a : k) : u.valuation K (i a) = v.valuation k a := by
  obtain ⟨e, e0, he⟩ := h.val
  obtain ⟨b, hb⟩ := hU u hu
  obtain ⟨π, hπ⟩ := u.valuation_exists_uniformizer K
  have hs : ∀ x : K, u.valuation K (star x) = u.valuation K x := fun x => (val_cPl u x).trans (by rw [hu])
  have : ∃ p : K, star p = p ∧ u.valuation K p = exp (-1) := by
    by_cases c : u.valuation K (π + star π) = exp (-1)
    · exact ⟨_, by simp [add_comm], c⟩
    have l : u.valuation K (π + star π) < exp (-1) :=
      lt_of_le_of_ne (Valuation.map_add_le _ hπ.le ((hs π).trans hπ).le) c
    refine ⟨π * b + star π * star (b : K), by simp [add_comm], ?_⟩
    have e1 : u.valuation K (-(π * (star (b : K) - b))) = exp (-1) := by
      rw [Valuation.map_neg, map_mul, hb, hπ, mul_one]
    rw [show π * b + star π * star (b : K) = -(π * (star (b : K) - b)) + (π + star π) * star (b : K) by ring,
      Valuation.map_add_eq_of_lt_left, e1]
    rw [e1, map_mul, hs]
    exact (mul_le_of_le_one_right' (u.valuation_le_one b)).trans_lt l
  obtain ⟨p, p1, p2⟩ := this
  obtain ⟨c, rfl⟩ := (H.hi p).1 p1
  have := congrArg log ((he c).symm.trans p2)
  rw [log_pow, log_exp, nsmul_eq_mul] at this
  obtain rfl : e = 1 := by
    have := Int.isUnit_iff.1 (isUnit_of_mul_isUnit_left (this ▸ isUnit_one.neg)); omega
  rw [he, pow_one]
end UnitaryTraceComparison.CMClassFieldTheory
end
end
section
open scoped NumberField Classical Pointwise ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A Filter WithZero
open ClassFieldsTheory hiding Pl
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.CMClassFieldTheory
variable {K : Type} [Field K] [NumberField K] [IsCMField K]
lemma ex_St : ∃ (k L : Fld) (_ : NumberField k) (_ : NumberField L) (i : k →+* K) (j : K →+* Qb), IsCMFieldIdentification L i j := by
  let F := maximalRealSubfield K
  let ι : K →ₐ[ℚ] Qb := IsAlgClosed.lift
  let κ : F →ₐ[ℚ] Qb := ι.comp (IsScalarTower.toAlgHom ℚ F K)
  let eM : K ≃+* ι.fieldRange := (AlgEquiv.ofInjectiveField ι).toRingEquiv
  let eK : F ≃+* κ.fieldRange := (AlgEquiv.ofInjectiveField κ).toRingEquiv
  refine ⟨κ.fieldRange, ι.fieldRange, .of_ringEquiv F _ eK, .of_ringEquiv K _ eM,
    (algebraMap F K).comp eK.symm.toRingHom, ι.toRingHom, fun a => congrArg Subtype.val (eK.apply_symm_apply a),
    fun z => Iff.rfl, fun x => (IsCMField.complexConj_eq_self_iff K x).trans
      ⟨fun h => ⟨eK ⟨x, h⟩, congrArg Subtype.val (eK.symm_apply_apply _)⟩, fun ⟨a, h⟩ => h ▸ (eK.symm a).2⟩⟩
section om
variable {k : Fld} [NumberField k] {ω : IdeleGroup₄ k →* ℤˣ} (h : IsOpenKernelHeckeCharacter₃ ω) (hr : ∀ v, ω (atR v (-1)) = -1)
include h
lemma finite_part_eq_one_of_infinite_eq_one {a : IdeleGroup₄ k} (h1 : ∀ v, ω (atI v (evI v a)) = 1) : ω (1, a.2) = 1 :=
  (openSub k ω.ker h.1).2.2.2 (1, a.2) h1 fun v => by
    rw [show ((1, a.2) : IdeleGroup₄ k).1.1 v = 1 from rfl, map_one]; exact one_mem _
include hr
lemma omega_eq_neg_one_pow_card_mul_finite_part (a : IdeleGroup₄ k) (T : Finset {v : InfinitePlace k // v.IsReal})
    (s : ∀ v, 0 < (a.1.1 v : ℝ) * if v ∈ T then -1 else 1) : ω a = (-1) ^ T.card * ω (1, a.2) := by
  have c := (openSub k ω.ker h.1).1
  rw [← Finset.prod_const, ← Fintype.prod_extend_by_one]
  conv_lhs => rw [idele_eq_real_mul_complex_mul_finite₂ a, map_mul, map_mul, c (x := ((1, a.1.2), 1)) ⟨rfl, fun _ => by simp⟩, mul_one, map_prod]
  refine congrArg (· * _) (Finset.prod_congr rfl fun v _ => ?_)
  have := s v
  split_ifs at this ⊢
  · obtain ⟨b, hb, e⟩ := S.neg_split v (b := a.1.1 v) (by linarith)
    rw [e, map_mul, c hb, mul_one, hr]
  · exact c (B.realIdele_mem_positiveArchimedean_of_pos v (by linarith))
end om
lemma par_a (hU : Unr K) (t : K) (h0 : t ≠ 0) (ht : star t = t)
    (he : ∀ u, conjPlace K u = u → Even (log (u.valuation K t))) (T : Finset (InfinitePlace K)) (hT : Odd T.card) :
    ¬ ∀ φ : K →+* ℂ, 0 < (φ t).re * if InfinitePlace.mk φ ∈ T then -1 else 1 := fun hs => by
  obtain ⟨k, L, _, _, i, j, H⟩ := ex_St (K := K)
  obtain ⟨ω, h1, h2, h3, -⟩ := H.art hU
  obtain ⟨ρ, hρ⟩ := H.rho
  obtain ⟨a, rfl⟩ := (H.hi t).1 ht
  let a' := Units.mk0 a fun e => h0 (by rw [e, map_zero])
  have := omega_eq_neg_one_pow_card_mul_finite_part h1 h3 (principalIdele₄ k a') (T.map ρ.toEmbedding) fun v => by
    obtain ⟨φ, rfl⟩ : ∃ φ, ρ (.mk φ) = v := ⟨(ρ.symm v).embedding, by simp⟩
    have := hs φ
    rw [hρ] at this
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    convert this using 2
    rfl
  rw [h1.2, Finset.card_map, hT.neg_one_pow, finite_part_eq_one_of_infinite_eq_one h1 fun v => ?_] at this
  · simp at this
  obtain ⟨d, e, hd⟩ := h2 v
  rw [e]
  obtain rfl | rfl := Int.units_eq_one_or d
  · exact one_zpow _
  obtain ⟨u, o, f⟩ := hd.1 (by simp)
  have := he u f
  rw [H.val hU o f, ← val_alg] at this
  exact this.neg.neg_one_zpow
lemma par_b (hU : Unr K) (n : Pl K → ℤ) (hn : ∀ᶠ u in cofinite, n u = 0) (ε : (K →+* ℂ) → ℝ)
    (e0 : ∀ φ, ε φ ≠ 0) (e1 : ∀ φ φ', InfinitePlace.mk φ = InfinitePlace.mk φ' → ε φ = ε φ')
    (T : Finset (InfinitePlace K)) (hT : Odd T.card) : ∃ (t : Kˣ) (η : ℝ), star (t : K) = t ∧ (η = 1 ∨ η = -1) ∧
      (∀ u, conjPlace K u = u → Even (log (u.valuation K t) + n u)) ∧
      ∀ φ : K →+* ℂ, 0 < (φ t).re * ε φ * if InfinitePlace.mk φ ∈ T then η else 1 := by
  obtain ⟨k, L, _, _, i, j, H⟩ := ex_St (K := K)
  obtain ⟨ω, h1, h2, h3, h4⟩ := H.art hU
  obtain ⟨ρ, hρ⟩ := H.rho
  let m : Pl k → ℤ := fun v => if h : ∃ u, PlaceLiesOverAlong₂ i v u ∧ conjPlace K u = u then n h.choose else 0
  obtain ⟨y, hy⟩ := ClassFieldsTheory.H.ideleDivisor_surjective (Finsupp.ofSupportFinite m (((eventually_cofinite.1 hn).image (und i)).subset
    fun v hv => by
      have h : ∃ u, PlaceLiesOverAlong₂ i v u ∧ conjPlace K u = u := by_contra fun h => hv (dif_neg h)
      exact ⟨h.choose, fun e => hv ((dif_pos h).trans e), placeUnder_eq_of_liesOver₂ h.choose_spec.1⟩))
  let T' := T.map ρ.toEmbedding
  let z : IdeleGroup₄ k := ((fun v => Units.mk0 _ (e0 (ρ.symm v).embedding), 1), y.2)
  let F : ℝˣ → IdeleGroup₄ k := fun η => ((fun v => if v ∈ T' then η else 1, 1), 1)
  have : ∃ η : ℝˣ, (η = 1 ∨ η = -1) ∧ ω (z * F η) = 1 := by
    obtain e | e := Int.units_eq_one_or (ω z)
    · exact ⟨1, .inl rfl, by rw [show F 1 = 1 from Prod.ext (Prod.ext (funext fun _ => ite_self _) rfl) rfl, mul_one, e]⟩
    · refine ⟨-1, .inr rfl, ?_⟩
      rw [map_mul, e, omega_eq_neg_one_pow_card_mul_finite_part h1 h3 (F (-1)) T' fun v => by by_cases h : v ∈ T' <;> simp [F, h], Finset.card_map,
        hT.neg_one_pow, show ((1, (F (-1)).2) : IdeleGroup₄ k) = 1 from rfl]
      simp
  obtain ⟨η, hη, e⟩ := this
  obtain ⟨t, b, e, b1, b2⟩ := h4 _ e
  refine ⟨Units.map i.toMonoidHom t, η, (H.hi _).2 ⟨t, rfl⟩, hη.imp (fun h => by simp [h]) fun h => by simp [h],
    fun u f => ?_, fun φ => ?_⟩
  · have o := liesOver_placeBelow₂ i u
    set v := und i u
    obtain ⟨d, e', hd⟩ := h2 v
    have ex : ∃ u, PlaceLiesOverAlong₂ i v u ∧ conjPlace K u = u := ⟨u, o, f⟩
    obtain rfl := (Int.units_eq_one_or d).resolve_left (hd.2 ex)
    have ev : Even (od (evI v b)) := by
      by_contra c
      have := b1 v
      rw [e', (Int.not_even_iff_odd.1 c).neg_one_zpow] at this
      simp at this
    have e2 : od (evI v y) = n u := (DFunLike.congr_fun hy v).trans ((dif_pos ex).trans
      (congrArg n (H.uniq o ex.choose_spec.1 f)))
    have e3 := congrArg (fun a => od (evI v a)) e
    simp only [map_mul, completion_ord_mul] at e3
    have e4 : od (evI v (principalIdele₄ k t)) = -log (u.valuation K (i t)) := by rw [H.val hU o f, ← val_alg]; rfl
    rw [e4, show evI v (F η) = 1 from Units.ext rfl, show evI v z = evI v y from rfl, e2] at e3
    have e5 : od (1 : (FinitePlaceCompletion v)ˣ) = 0 := one_mem (CompletionUnits v)
    change Even (log (u.valuation K (i t)) + n u)
    rw [show log (u.valuation K (i t)) + n u = od (evI v b) by omega]; exact ev
  · have e3 := congrArg (fun a : IdeleGroup₄ k => (a.1.1 (ρ (.mk φ)) : ℝ)) e
    have e4 : ε φ * (if InfinitePlace.mk φ ∈ T then (η : ℝ) else 1) = (φ (i t)).re * b.1.1 (ρ (.mk φ)) := by
      rw [hρ, e1 φ (ρ.symm (ρ (.mk φ))).embedding (by simp)]
      refine Eq.trans ?_ e3
      by_cases h : InfinitePlace.mk φ ∈ T <;> simp [z, F, T', h]
    change 0 < (φ (i t)).re * _ * _
    rw [mul_assoc, e4, ← mul_assoc]
    refine mul_pos (mul_self_pos.2 ?_) (b2 _)
    rw [hρ]; simp
end UnitaryTraceComparison.CMClassFieldTheory
end
end
section
open scoped NumberField Classical TensorProduct ComplexConjugate
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A Filter WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.CMClassFieldTheory
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {K : Type} [Field K] [NumberField K] [Algebra E K]
lemma card_over (v : InfinitePlace E) :
    (Finset.univ.filter fun W : InfinitePlace K => W.comap (algebraMap E K) = v).card = Module.finrank E K := by
  have : FiniteDimensional E K := Module.Finite.of_restrictScalars_finite ℚ E K
  let _ := v.embedding.toAlgebra
  rw [← AlgHom.card E K ℂ]
  symm
  have e : ∀ φ : K →ₐ[E] ℂ, φ.toRingHom.comp (algebraMap E K) = v.embedding := fun φ => RingHom.ext φ.commutes
  refine Finset.card_bij (fun φ _ => .mk φ.toRingHom) (fun φ _ => ?_) (fun φ _ ψ _ h => ?_) fun W hW => ?_
  · rw [Finset.mem_filter, InfinitePlace.comap_mk, e, v.mk_embedding]; simp
  · refine (InfinitePlace.mk_eq_iff.1 h).elim (fun h => AlgHom.coe_ringHom_injective h) fun h => ?_
    refine (IsTotallyComplex.complexEmbedding_not_isReal v.embedding (RingHom.ext fun a => ?_)).elim
    have := RingHom.congr_fun h (algebraMap E K a)
    exact (congrArg conj (φ.commutes a)).symm.trans (this.trans (ψ.commutes a))
  · have := (Finset.mem_filter.1 hW).2
    rw [← W.mk_embedding, InfinitePlace.comap_mk, ← v.mk_embedding] at this
    obtain h | h := InfinitePlace.mk_eq_iff.1 this
    · exact ⟨⟨W.embedding, RingHom.congr_fun h⟩, by simp, W.mk_embedding⟩
    · exact ⟨⟨ComplexEmbedding.conjugate W.embedding, RingHom.congr_fun h⟩, by simp,
        (InfinitePlace.mk_conjugate_eq _).trans W.mk_embedding⟩
include E in
lemma isCMField_of_map_star_eq_conj [StarRing K] (h : ∀ (φ : K →+* ℂ) x, φ (star x) = conj (φ x)) : IsCMField K := by
  have : IsTotallyComplex K := isTotallyComplex_of_algebra E K
  let σ : K ≃ₐ[ℚ] K := AlgEquiv.ofRingEquiv (f := starRingAut) (by simp)
  have hσ : ∀ φ : K →+* ℂ, ComplexEmbedding.IsConj φ σ := fun φ => RingHom.ext fun x => (h φ x).symm
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  have hσ' : Nat.card (Subgroup.zpowers σ) = 2 := by
    rw [Nat.card_zpowers, ComplexEmbedding.orderOf_isConj_two_of_ne_one (hσ φ)]
    exact (ComplexEmbedding.isConj_ne_one_iff (hσ φ)).mpr <| IsTotallyComplex.complexEmbedding_not_isReal φ
  let L := IntermediateField.fixedField (Subgroup.zpowers σ)
  have : IsTotallyReal L := ⟨fun w => by
    obtain ⟨W, rfl⟩ := w.comap_surjective (K := K)
    dsimp only
    rw [← W.mk_embedding, InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff]
    exact RingHom.ext fun x => (h _ _).symm.trans (congrArg W.embedding (x.2 ⟨σ, Subgroup.mem_zpowers σ⟩))⟩
  have : Algebra.IsQuadraticExtension L K := ⟨by rw [IntermediateField.finrank_fixedField_eq_card, hσ']⟩
  exact IsCMField.ofCMExtension L K
variable [IsCMField K] [StarModule E K]
lemma unr_up (hU : Unr E) : Unr K := fun u hu => by
  have o := liesOver_placeBelow₂ (algebraMap E K) u
  obtain ⟨b, hb⟩ := hU _ ((placeUnder_eq_of_liesOver₂ (hu ▸ liesOver_conjugate_places o)).symm)
  obtain ⟨e, -, he⟩ := o.val
  refine ⟨RingOfIntegers.mapRingHom (algebraMap E K) b, ?_⟩
  change u.valuation K (star (algebraMap E K b) - algebraMap E K b) = 1
  rw [star_alg, ← map_sub, he, hb, one_pow]
end
lemma star_ext {K : Type} [Field K] (a b : StarRing K) (h : ∀ x, a.star x = b.star x) : a = b := by
  rcases a with @⟨@⟨@⟨⟨f⟩, _⟩, _⟩, _⟩
  rcases b with @⟨@⟨@⟨⟨g⟩, _⟩, _⟩, _⟩
  obtain rfl : f = g := funext h
  rfl
end UnitaryTraceComparison.CMClassFieldTheory
end
end
