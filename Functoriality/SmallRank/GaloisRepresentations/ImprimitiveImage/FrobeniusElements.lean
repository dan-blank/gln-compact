import Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.ArithmeticStatement
section

namespace ImprimitiveImage

open NumberField IntermediateField

universe u

theorem notMem_of_coprime {S : Type*} [CommRing S] {P : Ideal S} (hP : P ≠ ⊤) {p n : ℕ}
    (hp : (p : S) ∈ P) (h : Nat.Coprime p n) : (n : S) ∉ P := fun hn => by
  obtain ⟨a, b, hab⟩ := Nat.Coprime.cast (R := S) h
  exact hP ((Ideal.eq_top_iff_one _).mpr
    (hab ▸ P.add_mem (P.mul_mem_left _ hp) (P.mul_mem_left _ hn)))

theorem eq_of_pow_eq {S : Type*} [CommRing S] [IsDomain S] {P : Ideal S} (hP : P.IsPrime)
    {a b : S} {n : ℕ} (h : a ^ n = b ^ n) (hab : a - b ∈ P) (hb : b ∉ P) (hn : (n : S) ∉ P) :
    a = b := by
  by_contra hne
  have h1 := geom_sum₂_mul a b n
  rw [h, sub_self, mul_eq_zero, sub_eq_zero] at h1
  have h2 := congrArg (Ideal.Quotient.mk P) (h1.resolve_right hne)
  simp only [map_sum, map_mul, map_pow, Ideal.Quotient.eq.mpr hab, map_zero] at h2
  rw [geom_sum₂_self, ← map_natCast (Ideal.Quotient.mk P), ← map_pow, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem] at h2
  exact (hP.mem_or_mem h2).elim hn fun h3 => hb (hP.mem_of_pow_mem _ h3)

variable {Ω : Type u} [Field Ω] [NumberField Ω]

omit [NumberField Ω] in
theorem exists_int {x : Ω} {n : ℕ} (hn : 0 < n) {c : ℤ} (h : x ^ n = c) : ∃ y : 𝓞 Ω, (y : Ω) = x :=
  ⟨⟨x, IsIntegral.of_pow hn (by rw [h]; exact isIntegral_algebraMap (R := ℤ) (x := c))⟩, rfl⟩

theorem coe_smul_int (σ : Ω ≃ₐ[ℚ] Ω) (y : 𝓞 Ω) : ((σ • y : 𝓞 Ω) : Ω) = σ y := rfl

theorem root_fix {P : Ideal (𝓞 Ω)} (hP : P.IsPrime) {σ : Ω ≃ₐ[ℚ] Ω} {ζ : Ω} {n k : ℕ} (hn : 0 < n)
    (hζ : ζ ^ n = 1) (hnP : (n : 𝓞 Ω) ∉ P) (h : ∀ x : 𝓞 Ω, σ • x - x ^ k ∈ P) : σ ζ = ζ ^ k := by
  obtain ⟨y, rfl⟩ := exists_int hn (c := 1) (by simpa using hζ)
  have hy : y ^ n = 1 := RingOfIntegers.ext (by simpa using hζ)
  have h1 : (y ^ k) ^ n = 1 := by rw [pow_right_comm, hy, one_pow]
  have := eq_of_pow_eq hP (a := σ • y) (b := y ^ k) (n := n) (by rw [← smul_pow', hy, h1, smul_one])
    (h y) (fun h2 => hP.ne_top ((Ideal.eq_top_iff_one _).mpr
      (h1 ▸ P.pow_mem_of_mem h2 n hn))) hnP
  rw [← coe_smul_int, this]
  simp

theorem frob_root {σ : Ω ≃ₐ[ℚ] Ω} {p n : ℕ} (h : IsFrobeniusAboveRationalPrime Ω σ p) (hn : 0 < n) (hc : Nat.Coprime p n)
    {ζ : Ω} (hζ : ζ ^ n = 1) : σ ζ = ζ ^ p := by
  obtain ⟨P, hP, hp, h⟩ := h
  exact root_fix hP hn hζ (notMem_of_coprime hP.ne_top hp hc) h

theorem sq_fix (σ : Ω ≃ₐ[ℚ] Ω) {δ : Ω} {d : ℕ} (h : δ ^ 2 = -(d : Ω)) : σ δ = δ ∨ σ δ = -δ :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, h, map_neg, map_natCast])

theorem exists_conj [IsGalois ℚ Ω] (φ : Ω →+* ℂ) :
    ∃ c : Ω ≃ₐ[ℚ] Ω, ∀ x, φ (c x) = star (φ x) := by
  obtain ⟨σ, h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
  exact ⟨σ.symm, fun x => RingHom.congr_fun h x⟩

theorem t94 : SplitPrimesNonPowerResidue.{u} := by
  intro Ω _ _ _ m s p d δ ζ α hm hm2 hs hp hδ hζ hα
  have hms : 0 < m ^ s := pow_pos hm.pos s
  have hex : ∃ σ : Ω ≃ₐ[ℚ] Ω, σ δ = δ ∧ σ ζ = ζ ∧ σ α ≠ α := by
    by_contra! hfix
    have hcomm : ∀ σ τ : Ω ≃ₐ[ℚ] Ω, σ (τ α) = τ (σ α) := by
      intro σ τ
      have h1 : σ (τ δ) = τ (σ δ) := by
        rcases sq_fix σ hδ with a | a <;> rcases sq_fix τ hδ with b | b <;> simp [a, b]
      have : NeZero (m ^ s) := ⟨hms.ne'⟩
      have h2 : σ (τ ζ) = τ (σ ζ) := by
        obtain ⟨i, -, a⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow, hζ.1, map_one])
        obtain ⟨j, -, b⟩ := hζ.eq_pow_of_pow_eq_one (ξ := τ ζ) (by rw [← map_pow, hζ.1, map_one])
        rw [← a, ← b, map_pow, map_pow, ← a, ← b, pow_right_comm]
      have h3 := hfix ((τ * σ)⁻¹ * (σ * τ)) (by simp [h1]) (by simp [h2])
      simpa [AlgEquiv.symm_apply_eq] using h3
    obtain ⟨φ⟩ : Nonempty (Ω →+* ℂ) := inferInstance
    obtain ⟨c, hc⟩ := exists_conj φ
    have hn : ∀ τ : Ω ≃ₐ[ℚ] Ω, ‖φ (τ α)‖ = ‖φ α‖ := fun τ =>
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm.ne_zero).mp (by
        rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow, ← map_pow, hα, map_natCast])
    have hβ : ∀ τ : Ω ≃ₐ[ℚ] Ω, τ (α * c α) = α * c α := fun τ => φ.injective (by
      rw [map_mul τ, hcomm τ c, map_mul, map_mul, hc, hc, Complex.star_def, Complex.mul_conj',
        Complex.mul_conj', hn])
    obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) _).mpr hβ
    have h1 : q ^ m = (p : ℚ) ^ 2 := (algebraMap ℚ Ω).injective (by
      rw [map_pow, hq, mul_pow, ← map_pow, hα, map_natCast, map_pow, map_natCast, sq])
    have := Fact.mk hp
    have h2 := congrArg (padicValRat p) h1
    rw [padicValRat.pow, padicValRat.pow, padicValRat.self hp.one_lt] at h2
    have h3 : (m : ℤ) ∣ (2 : ℕ) := ⟨_, by rw [h2, mul_one]⟩
    exact hm2 ((Nat.prime_dvd_prime_iff_eq hm Nat.prime_two).mp (by exact_mod_cast h3))
  obtain ⟨σ, h1, h2, h3⟩ := hex
  refine ⟨σ, h1, h2, fun t ht htm htp hF => ?_⟩
  have hc : Nat.Coprime t m := (Nat.coprime_primes ht hm).mpr htm
  have hmod : t ≡ 1 [MOD m ^ s] := by
    have h4 := frob_root hF hms (hc.pow_right s) hζ.1
    have hf : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hms, hζ.1⟩
    rw [hζ.eq_orderOf, ← hf.pow_eq_pow_iff_modEq, ← h4, h2, pow_one]
  refine ⟨hmod, fun ⟨x, hx⟩ => h3 ?_⟩
  obtain ⟨P, hP, htP, hF⟩ := hF
  obtain ⟨k, hk⟩ : m ∣ t - 1 :=
    (dvd_pow_self m (by omega)).trans ((Nat.modEq_iff_dvd' ht.one_le).mp hmod.symm)
  have := Fact.mk ht
  have hcp : Nat.Coprime t p := (Nat.coprime_primes ht hp).mpr htp
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne_zero, eq_comm, ZMod.natCast_eq_zero_iff] at hx
    exact htp ((Nat.prime_dvd_prime_iff_eq ht hp).mp hx)
  have h5 : (t : ℤ) ∣ (p : ℤ) ^ k - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← hx, ← pow_mul, ← hk, ZMod.pow_card_sub_one_eq_one hx0, sub_self]
  have h6 : (p : 𝓞 Ω) ^ k - 1 ∈ P := by
    have := map_dvd (Int.castRingHom (𝓞 Ω)) h5
    exact P.mem_of_dvd (by simpa using this) htP
  obtain ⟨y, rfl⟩ := exists_int hm.pos (c := p) (by simpa using hα)
  have hy : y ^ m = p := RingOfIntegers.ext (by simpa using hα)
  have h7 : σ • y - y ∈ P := by
    have : σ • y - y = (σ • y - y ^ t) + y * ((p : 𝓞 Ω) ^ k - 1) := by
      rw [← hy, ← pow_mul, ← hk, mul_sub, ← pow_succ', Nat.sub_add_cancel ht.one_le]
      ring
    rw [this]
    exact P.add_mem (hF y) (P.mul_mem_left _ h6)
  have h8 := eq_of_pow_eq hP (n := m)
    (RingOfIntegers.ext (by
      rw [← smul_pow', hy]
      exact map_natCast σ p)) h7
    (fun h => notMem_of_coprime hP.ne_top htP hcp (hy ▸ P.pow_mem_of_mem h m hm.pos))
    (notMem_of_coprime hP.ne_top htP hc)
  rw [← coe_smul_int, h8]

theorem zP0 : ExistsSplitPrimeNotOneMod.{u} := by
  intro Ω _ _ _ K _ d δ ζ hd h3 hK hδ hζ
  have := Fact.mk hd
  have hcyc : IsCyclotomicExtension {d} ℚ ℚ⟮ζ⟯ :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hnot : ζ ∉ K ⊔ ℚ⟮δ⟯ := by
    intro hmem
    have hdis : K.LinearDisjoint ℚ⟮ζ⟯ := by
      refine linearDisjoint_of_isGalois_isCoprime_discr _ K _ ?_
      rw [IsCyclotomicExtension.Rat.discr_prime d ℚ⟮ζ⟯]
      refine IsCoprime.mul_right ((isCoprime_one_right.neg_right).pow_right) (IsCoprime.pow_right ?_)
      exact ((Nat.prime_iff_prime_int.mp hd).irreducible.coprime_iff_not_dvd.mpr hK).symm
    have h1 := hdis.finrank_sup
    rw [IsCyclotomicExtension.Rat.finrank d ℚ⟮ζ⟯, Nat.totient_prime hd] at h1
    have h2 : K ⊔ ℚ⟮ζ⟯ ≤ K ⊔ ℚ⟮δ⟯ := sup_le le_sup_left (adjoin_simple_le_iff.mpr hmem)
    have h4 : Module.finrank ℚ ℚ⟮δ⟯ ≤ 2 := by
      rw [adjoin.finrank (Algebra.IsIntegral.isIntegral δ)]
      have hm := Polynomial.monic_X_pow_add_C (d : ℚ) two_ne_zero
      have := Polynomial.natDegree_le_natDegree (minpoly.min ℚ δ hm (by simp [hδ]))
      rwa [Polynomial.natDegree_X_pow_add_C] at this
    have h5 := (finrank_le_of_le_right h2).trans (finrank_sup_le K ℚ⟮δ⟯)
    have h6 : 0 < Module.finrank ℚ K := Module.finrank_pos
    have h7 : 3 ≤ d - 1 := by omega
    rw [h1] at h5
    nlinarith
  rw [← IsGalois.fixedField_fixingSubgroup (K ⊔ ℚ⟮δ⟯), mem_fixedField_iff] at hnot
  push Not at hnot
  obtain ⟨σ, h1, h2⟩ := hnot
  rw [IntermediateField.mem_fixingSubgroup_iff] at h1
  refine ⟨σ, fun x hx => h1 x (le_sup_left (a := K) hx),
    h1 δ (le_sup_right (b := ℚ⟮δ⟯) (mem_adjoin_simple_self ℚ δ)), fun p hp hpd hF hmod => h2 ?_⟩
  have hf : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hd.pos, hζ.1⟩
  rw [hζ.eq_orderOf, ← hf.pow_eq_pow_iff_modEq, pow_one] at hmod
  rw [frob_root hF hd.pos ((Nat.coprime_primes hp hd).mpr hpd) hζ.1, hmod]

end ImprimitiveImage
end
section

namespace ImprimitiveImage

open NumberField IntermediateField

universe u

variable {Ω : Type u} [Field Ω] [NumberField Ω] [IsGalois ℚ Ω]

theorem card_inertia_tower (F : IntermediateField ℚ Ω) {d : ℕ} (hd : d.Prime) (P : Ideal (𝓞 Ω))
    [P.IsPrime] [P.LiesOver (Ideal.span {(d : ℤ)})] :
    Nat.card (P.inertia (Ω ≃ₐ[ℚ] Ω)) = (P.under (𝓞 F)).ramificationIdx ℤ *
      Nat.card ↥(P.inertia (Ω ≃ₐ[ℚ] Ω) ⊓ fixingSubgroup (Ω ≃ₐ[ℚ] Ω) (F : Set Ω) :
        Subgroup (Ω ≃ₐ[ℚ] Ω)) := by
  have hp : Prime (d : ℤ) := Nat.prime_iff_prime_int.mp hd
  have : (Ideal.span {(d : ℤ)}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hne : Ideal.span {(d : ℤ)} ≠ ⊥ := by simpa using hd.ne_zero
  have hP : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hne P
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  have : (Ideal.span {(d : ℤ)}).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hne
  have g1 : IsGaloisGroup (fixingSubgroup (Ω ≃ₐ[ℚ] Ω) (F : Set Ω)) F Ω :=
    IsGaloisGroup.intermediateField (Ω ≃ₐ[ℚ] Ω) ℚ Ω F
  have g2 : IsGaloisGroup (fixingSubgroup (Ω ≃ₐ[ℚ] Ω) (F : Set Ω)) (𝓞 F) (𝓞 Ω) :=
    IsGaloisGroup.of_isFractionRing _ (𝓞 F) (𝓞 Ω) F Ω
  have h1 := Ideal.card_inertia_eq_ramificationIdxIn (G := Ω ≃ₐ[ℚ] Ω) (Ideal.span {(d : ℤ)}) P
  have h2 := Ideal.card_inertia_eq_ramificationIdxIn
    (G := fixingSubgroup (Ω ≃ₐ[ℚ] Ω) (F : Set Ω)) (P.under (𝓞 F)) P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ P (Ω ≃ₐ[ℚ] Ω)] at h1
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ P
    (fixingSubgroup (Ω ≃ₐ[ℚ] Ω) (F : Set Ω))] at h2
  rw [h1, Ideal.ramificationIdx_tower (P.under (𝓞 F)) P, ← h2]
  congr 1
  rw [← AddSubgroup.inertia_map_subtype, Subgroup.card_subtype]

theorem inertia_le_iff (F : IntermediateField ℚ Ω) {d : ℕ} (hd : d.Prime) (P : Ideal (𝓞 Ω))
    [P.IsPrime] [P.LiesOver (Ideal.span {(d : ℤ)})] :
    (∀ τ ∈ P.inertia (Ω ≃ₐ[ℚ] Ω), ∀ x ∈ F, τ x = x) ↔ (P.under (𝓞 F)).ramificationIdx ℤ = 1 := by
  have h := card_inertia_tower F hd P
  constructor
  · intro h1
    rw [inf_of_le_left (fun τ hτ => (_root_.mem_fixingSubgroup_iff _).mpr (h1 τ hτ))] at h
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos (by rw [← h, one_mul])).symm
  · intro h1 τ hτ
    rw [h1, one_mul] at h
    have := Subgroup.eq_of_le_of_card_ge inf_le_left h.le
    exact (_root_.mem_fixingSubgroup_iff _).mp (inf_eq_left.mp this hτ)

theorem zP1 : ExistsPrimeConjugationFrobenius.{u} := by
  intro Ω _ _ _ K _ _ d n δ ζ hd hK hδ hn hdn hζ
  have hp : Prime (d : ℤ) := Nat.prime_iff_prime_int.mp hd
  have : (Ideal.span {(d : ℤ)}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hne : Ideal.span {(d : ℤ)} ≠ ⊥ := by simpa using hd.ne_zero
  obtain ⟨⟨P, hP, hlo⟩⟩ : Nonempty ((Ideal.span {(d : ℤ)}).primesOver (𝓞 Ω)) := inferInstance
  have hdP : (d : 𝓞 Ω) ∈ P := by
    have : (d : ℤ) ∈ P.under ℤ := hlo.over ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.under_def, Ideal.mem_comap] using this
  have hIK := (inertia_le_iff K hd P).mpr
    (((not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hp).mp hK).ramificationIdx_eq_one inferInstance)
  obtain ⟨τ, hτ, hτδ⟩ : ∃ τ ∈ P.inertia (Ω ≃ₐ[ℚ] Ω), τ δ ≠ δ := by
    by_contra! h
    have h1 := (inertia_le_iff ℚ⟮δ⟯ hd P).mp (fun τ hτ x hx => by
      have : ℚ⟮δ⟯ ≤ fixedField (Subgroup.zpowers τ) := by
        rw [adjoin_simple_le_iff, mem_fixedField_iff]
        intro g hg
        exact h g (Subgroup.zpowers_le.mpr hτ hg)
      exact (mem_fixedField_iff _ _).mp (this hx) τ (Subgroup.mem_zpowers τ))
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(d : ℤ)}) _ hne] at h1
    have h2 : (AdjoinSimple.gen ℚ δ) ^ 2 = ((-d : ℤ) : ℚ⟮δ⟯) := Subtype.ext (by simpa using hδ)
    obtain ⟨y, hy⟩ := exists_int two_pos h2
    have h3 : y ^ 2 = -(d : 𝓞 ℚ⟮δ⟯) := RingOfIntegers.ext (by simpa [hy] using h2)
    have h4 : (d : 𝓞 ℚ⟮δ⟯) ∈ P.under (𝓞 ℚ⟮δ⟯) := by
      simpa [Ideal.under_def, Ideal.mem_comap] using hdP
    have h5 : y ∈ P.under (𝓞 ℚ⟮δ⟯) :=
      Ideal.IsPrime.mem_of_pow_mem inferInstance 2 (h3 ▸ neg_mem h4)
    refine (Ideal.ramificationIdx'_ne_one_iff ?_).mpr ?_ h1
    · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      simpa using h4
    · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      have := neg_mem (Ideal.pow_mem_pow h5 2)
      rw [h3, neg_neg] at this
      simpa using this
  have hτζ : τ ζ = ζ := by
    simpa using root_fix hP (k := 1) hn hζ.1
      (notMem_of_coprime hP.ne_top hdP ((Nat.Prime.coprime_iff_not_dvd hd).mpr hdn))
      (fun x => by simpa using hτ x)
  obtain ⟨φ⟩ : Nonempty (Ω →+* ℂ) := inferInstance
  obtain ⟨c, hc⟩ := exists_conj φ
  have hcK : ∀ x ∈ K, c x = x := fun x hx => φ.injective (by
    rw [hc]
    exact RingHom.congr_fun
      (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap K Ω))) ⟨x, hx⟩)
  have hcδ : c δ = -δ := by
    refine (sq_fix c hδ).resolve_left fun h => ?_
    have h1 := hc δ
    rw [h] at h1
    have h2 : φ δ * star (φ δ) = -(d : ℂ) := by rw [← h1, ← sq, ← map_pow, hδ]; simp
    rw [Complex.star_def, Complex.mul_conj] at h2
    have h3 : Complex.normSq (φ δ) = -(d : ℝ) := by exact_mod_cast h2
    have h4 := Complex.normSq_nonneg (φ δ)
    have h5 : (0 : ℝ) < d := by exact_mod_cast hd.pos
    linarith
  have hcζ : c ζ = ζ⁻¹ := φ.injective (by
    rw [hc, map_inv₀, Complex.inv_eq_conj
      (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ.1, map_one]) hn.ne')]
    rfl)
  have hσζ : (c * τ) ζ = ζ⁻¹ := by rw [AlgEquiv.mul_apply, hτζ, hcζ]
  refine ⟨c * τ, fun x hx => by rw [AlgEquiv.mul_apply, hIK τ hτ x hx, hcK x hx], ?_, hσζ,
    fun p hpp hpn hF => ?_⟩
  · rw [AlgEquiv.mul_apply, (sq_fix τ hδ).resolve_left hτδ, map_neg, hcδ, neg_neg]
  · refine hζ.dvd_of_pow_eq_one _ ?_
    rw [pow_succ, ← frob_root hF hn ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpn) hζ.1, hσζ,
      inv_mul_cancel₀ (hζ.ne_zero hn.ne')]

end ImprimitiveImage
end
section

namespace ImprimitiveImage

universe u

section
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {m : ℕ}

theorem eigenbasis (A : Module.End F V) (μ : Fin m → F) (hm : 1 ≤ m) (hV : Module.finrank F V = m)
    (hμ : Function.Injective μ) (h : ∀ j, A.HasEigenvalue (μ j)) :
    ∃ u : Module.Basis (Fin m) F V, ∀ j, A (u j) = μ j • u j := by
  choose w hw using fun j => (h j).exists_hasEigenvector
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank (A.eigenvectors_linearIndependent' μ hμ w hw)
    (by simp [hV]), fun j => ?_⟩
  simpa using (hw j).apply_eq_smul

end

theorem perm_eq_one {m n : ℕ} (τ : Equiv.Perm (Fin m)) (h : τ ^ n = 1)
    (hc : Nat.Coprime n m.factorial) : τ = 1 := by
  rw [← orderOf_eq_one_iff]
  refine Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_of_pow_eq_one h) ?_
  simpa [Fintype.card_perm] using orderOf_dvd_card (x := τ)

theorem reductionInducedFromUnramified_holds : ReductionInducedFromUnramified.{u} := by
  intro k V _ _ _ m β z A hm hV hβ hz h
  have hμ : Function.Injective fun j : Fin m => β * z ^ j.val := fun i j hij =>
    Fin.ext (pow_injOn_Iio_orderOf (x := z) (by simp [hz]) (by simp [hz]) (mul_left_cancel₀ hβ hij))
  obtain ⟨u, hu⟩ := eigenbasis A _ hm hV hμ fun j => h j
  have hpow : ∀ n j, (A ^ n) (u j) = (β * z ^ j.val) ^ n • u j := by
    intro n j
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hu, smul_smul, pow_succ]
  have hli : LinearIndependent k fun i : Fin m => (A ^ i.val) (∑ j, u j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h2 : ∀ j : Fin m, ∑ i : Fin m, c i * (β * z ^ j.val) ^ i.val = 0 := by
      intro j
      have := congrArg (fun y => u.repr y j) hc
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
        map_zero, Finsupp.zero_apply, hpow, u.repr_self, Finsupp.single_apply] at this
      simpa using this
    exact congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hμ h2)
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨∑ j, u j, basisOfLinearIndependentOfCardEqFinrank hli (by simp [hV]), fun i => by simp,
    u.ext fun j => ?_⟩
  rw [hpow, mul_pow, ← pow_mul, mul_comm j.val, pow_mul, show z ^ m = 1 from hz ▸ pow_orderOf_eq_one z,
    Module.algebraMap_end_apply, one_pow, mul_one]

end ImprimitiveImage
end
