import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.DegreeSum
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.GaloisBrauerInduction
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
section
open NumberField IsDedekindDomain Filter IntermediateField
namespace SymmetricPowerDeduction.GlobalParameters₂
variable {F K L L' : TotallyRealSubfield}

noncomputable abbrev oi (h : F ≤ K) : 𝓞 F.K →+* 𝓞 K.K := RingOfIntegers.mapRingHom (incl h)

theorem eIdx_pos (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) : 0 < placeRamificationIdx h w := by
  let _ := (incl h).toAlgebra
  have : w.asIdeal.LiesOver (finitePlaceBelow h w).asIdeal := ⟨rfl⟩
  have := w.isPrime
  exact Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal
    (finitePlaceBelow h w).ne_bot)
theorem fIdx_pos (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) : 0 < placeResidueDeg h w := by
  let _ := (incl h).toAlgebra
  have : w.asIdeal.LiesOver (finitePlaceBelow h w).asIdeal := ⟨rfl⟩
  have := (finitePlaceBelow h w).isMaximal
  rw [fIdx_eq]; exact Ideal.inertiaDeg'_pos _ _
theorem two_le_eIdx (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) {a} (h1 : a ∈ (finitePlaceBelow h w).asIdeal)
    (h2 : a ∉ (finitePlaceBelow h w).asIdeal ^ 2) (h3 : oi h a ∈ w.asIdeal ^ 2) : 2 ≤ placeRamificationIdx h w := by
  set p := (finitePlaceBelow h w).asIdeal
  have e : Ideal.span {a} ⊔ p ^ 2 = p ^ 1 :=
    Ideal.eq_prime_pow_of_succ_lt_of_le (finitePlaceBelow h w).ne_bot
      (lt_of_le_of_ne le_sup_right fun e => h2 (e ▸ Ideal.mem_sup_left (Ideal.subset_span rfl)))
      (by rw [pow_one]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 h1)
            (Ideal.pow_le_self two_ne_zero))
  have m : p.map (oi h) ≤ w.asIdeal := Ideal.map_le_iff_le_comap.2 le_rfl
  have : p.map (oi h) ≤ w.asIdeal ^ 2 := by
    conv_lhs => rw [← pow_one p, ← e, Ideal.map_sup, Ideal.map_pow, Ideal.map_span,
      Set.image_singleton]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 h3) (Ideal.pow_right_mono m 2)
  refine le_csSup (by_contra fun hb => (eIdx_pos h w).ne' ?_) this
  exact Nat.sSup_of_not_bddAbove hb
theorem eIdx_le (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) : placeRamificationIdx h w ≤ rk F K := by
  rw [← sum_deg h (below h (.inl w))]
  exact (Nat.le_mul_of_pos_right _ (fIdx_pos h w)).trans
    (Finset.single_le_sum (f := deg h) (a := .inl w) (fun _ _ => Nat.zero_le _) (by simp))
theorem exists_above (h : F ≤ K) (v : TotallyRealFieldFinitePlace F) : ∃ w, finitePlaceBelow h w = v := by
  obtain ⟨w | w, hw, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_deg h (.inl v)).trans_ne (rk_pos h).ne')
  · exact ⟨w, by simpa using hw⟩
  · simp at hw

theorem repr_quad {θ : Om} {c : Om} (hc : c ∈ L.K) (e : θ * θ = θ + c) {x : Om}
    (hx : x ∈ L.K ⊔ ℚ⟮θ⟯) : ∃ u ∈ L.K, ∃ v ∈ L.K, x = u + v * θ := by
  let S : Subalgebra ℚ Om :=
    { carrier := {x | ∃ u ∈ L.K, ∃ v ∈ L.K, x = u + v * θ}
      mul_mem' := by
        rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
        exact ⟨u * u' + v * v' * c, add_mem (mul_mem hu hu') (mul_mem (mul_mem hv hv') hc),
          u * v' + v * u' + v * v', add_mem (add_mem (mul_mem hu hv') (mul_mem hv hu'))
            (mul_mem hv hv'), by linear_combination v * v' * e⟩
      add_mem' := by
        rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
        exact ⟨u + u', add_mem hu hu', v + v', add_mem hv hv', by ring⟩
      algebraMap_mem' := fun q => ⟨_, L.K.algebraMap_mem q, 0, zero_mem _, by simp⟩ }
  let T := S.toIntermediateField fun x hx =>
    S.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  have : L.K ⊔ ℚ⟮θ⟯ ≤ T := sup_le (fun x hx => ⟨x, hx, 0, zero_mem _, by simp⟩)
    (adjoin_simple_le_iff.2 ⟨0, zero_mem _, 1, one_mem _, by simp⟩)
  exact this hx

theorem exists_theta (h : L ≤ L') {θ : Om} (c : 𝓞 L.K) (e : θ * θ = θ + (c : L.K))
    (g : L'.K = L.K ⊔ ℚ⟮θ⟯) : ∃ t : 𝓞 L'.K, ((t : L'.K) : Om) = θ ∧ t * t = t + oi h c := by
  have m : θ ∈ L'.K := g ▸ (le_sup_right : ℚ⟮θ⟯ ≤ L.K ⊔ ℚ⟮θ⟯) (mem_adjoin_simple_self ℚ θ)
  have e' : (⟨θ, m⟩ : L'.K) * ⟨θ, m⟩ = ⟨θ, m⟩ + (oi h c : L'.K) := Subtype.ext e
  have i : IsIntegral (𝓞 L'.K) (⟨θ, m⟩ : L'.K) :=
    ⟨Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C (oi h c)), by monicity!, by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      rw [sq, e']; exact sub_self _⟩
  exact ⟨⟨⟨θ, m⟩, isIntegral_trans (A := 𝓞 L'.K) _ i⟩, rfl, RingOfIntegers.ext e'⟩

theorem quad_ext (h : L ≤ L') {θ : Om} (c : 𝓞 L.K) (e : θ * θ = θ + (c : L.K))
    (g : L'.K = L.K ⊔ ℚ⟮θ⟯) (q : TotallyRealFieldFinitePlace L) (h1 : 1 + 4 * c ∈ q.asIdeal) (h2 : 1 + 4 * c ∉ q.asIdeal ^ 2) :
    rk L L' = 2 ∧ (∀ w, c ∈ (finitePlaceBelow h w).asIdeal → deg h (.inl w) = 1) ∧
    ∀ w, 1 + 4 * c ∈ (finitePlaceBelow h w).asIdeal → 1 + 4 * c ∉ (finitePlaceBelow h w).asIdeal ^ 2 → placeRamificationIdx h w = 2 := by
  classical
  let _ := (incl h).toAlgebra
  obtain ⟨t, ht, et⟩ := exists_theta h c e g
  have rp : ∀ x : L'.K, ∃ u v : L.K, x = algebraMap _ _ u + algebraMap _ _ v * (t : L'.K) := fun x => by
    obtain ⟨u, hu, v, hv, e⟩ := repr_quad (x := x) (c : L.K).2 e (g.le x.2)
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, Subtype.ext (by rw [e, ← ht]; rfl)⟩
  have le : rk L L' ≤ 2 := by
    rw [rk_eq h]
    refine (finrank_le_of_span_eq_top (v := ![1, (t : L'.K)]) (eq_top_iff.2 fun x _ => ?_)).trans
      (by simp)
    obtain ⟨u, v, rfl⟩ := rp x
    rw [Algebra.algebraMap_eq_smul_one u, ← Algebra.smul_def]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have ram : ∀ w, 1 + 4 * c ∈ (finitePlaceBelow h w).asIdeal → 1 + 4 * c ∉ (finitePlaceBelow h w).asIdeal ^ 2 →
      2 ≤ placeRamificationIdx h w := fun w a b => by
    have e2 : oi h (1 + 4 * c) = (2 * t - 1) ^ 2 := by
      rw [map_add, map_mul, map_one, map_ofNat]; linear_combination (-4) * et
    have : oi h (1 + 4 * c) ∈ w.asIdeal := a
    refine two_le_eIdx h w a b ?_
    rw [e2] at this ⊢
    exact Ideal.pow_mem_pow (w.isPrime.mem_of_pow_mem 2 this) 2
  have r2 : rk L L' = 2 := by
    obtain ⟨w, rfl⟩ := exists_above h q
    exact le_antisymm le ((ram w h1 h2).trans (eIdx_le h w))
  refine ⟨r2, fun w hw => ?_, fun w a b => le_antisymm (r2 ▸ eIdx_le h w) (ram w a b)⟩
  have : Algebra.IsQuadraticExtension L.K L'.K := ⟨(rk_eq h).symm.trans r2⟩
  have : Nontrivial (L'.K ≃ₐ[L.K] L'.K) := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [IsGalois.card_aut_eq_finrank, ← rk_eq h, r2]; norm_num)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : L'.K ≃ₐ[L.K] L'.K)
  let s : 𝓞 L'.K →+* 𝓞 L'.K := RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom
  have so : ∀ x, s (oi h x) = oi h x := fun x => RingOfIntegers.ext (σ.commutes (x : L.K))
  have st : s t = 1 - t := by
    have a := congrArg s et
    rw [map_mul, map_add, so] at a
    have : (s t - t) * (s t - (1 - t)) = 0 := by linear_combination a - et
    refine sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left fun b => hσ (AlgEquiv.ext fun x => ?_))
    have b : σ t = t := congrArg (fun z : 𝓞 L'.K => (z : L'.K)) (sub_eq_zero.1 b)
    obtain ⟨u, v, rfl⟩ := rp x
    simp [b]
  have cm : (w.asIdeal.comap s).comap (oi h) = (finitePlaceBelow h w).asIdeal := by
    ext x; rw [Ideal.mem_comap, Ideal.mem_comap, so]; rfl
  have := w.isPrime
  let w' : TotallyRealFieldFinitePlace L' := ⟨w.asIdeal.comap s, inferInstance, fun e => (finitePlaceBelow h w).ne_bot (by
    rw [← cm, e]; exact Ideal.comap_bot_of_injective _ (RingOfIntegers.algebraMap.injective L.K L'.K))⟩
  have bw : finitePlaceBelow h w' = finitePlaceBelow h w := HeightOneSpectrum.ext cm
  have ne : w ≠ w' := fun e => by
    have a : ∀ x, x ∈ w.asIdeal → s x ∈ w.asIdeal := fun x hx => (e ▸ hx : x ∈ w'.asIdeal)
    have b : t * (t - 1) ∈ w.asIdeal := by
      rw [show t * (t - 1) = oi h c by linear_combination et]; exact hw
    refine this.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rcases this.mem_or_mem b with b | b
    · simpa [st] using add_mem (a _ b) b
    · have := a _ b
      rw [map_sub, map_one, st] at this
      have := neg_mem (add_mem this b)
      rwa [show -(1 - t - 1 + (t - 1)) = 1 by ring] at this
  have sm := sum_deg h (.inl (finitePlaceBelow h w))
  have sub : ({.inl w, .inl w'} : Finset (Pl L')) ⊆ above h (.inl (finitePlaceBelow h w)) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [bw]
  have := Finset.sum_le_sum_of_subset (f := deg h) sub
  rw [Finset.sum_pair (by simpa using ne), sm, r2] at this
  have p1 : 0 < deg h (.inl w) := Nat.mul_pos (eIdx_pos h w) (fIdx_pos h w)
  have p2 : 0 < deg h (.inl w') := Nat.mul_pos (eIdx_pos h w') (fIdx_pos h w')
  omega
end SymmetricPowerDeduction.GlobalParameters₂
end
section
open NumberField IsDedekindDomain Filter IntermediateField
namespace SymmetricPowerDeduction.GlobalParameters₂
variable {F K L : TotallyRealSubfield}

theorem infinite_FP (F : TotallyRealSubfield) : Infinite (TotallyRealFieldFinitePlace F) := by
  choose v hv using fun p : Nat.Primes => exists_liesOverRationalPrime F p p.2
  exact Infinite.of_injective v fun p q e => by
    by_contra h
    exact not_liesOverRationalPrime_and_of_coprime (v p) ((Nat.coprime_primes p.2 q.2).2 fun e => h (Subtype.ext e))
      ⟨hv p, e ▸ hv q⟩

theorem exists_c (D : Finset (TotallyRealFieldFinitePlace F)) (v : TotallyRealFieldFinitePlace F) (hD : v ∉ D) (h2 : ¬ Dv v 2) : ∃ c : 𝓞 F.K,
    (∀ p ∈ D, c ∈ p.asIdeal) ∧ 1 + 4 * c ∈ v.asIdeal ∧ 1 + 4 * c ∉ v.asIdeal ^ 2 ∧
    ∀ φ : F.K →+* ℂ, 0 < (φ (c : F.K)).re := by
  let I : Ideal (𝓞 F.K) := ∏ p ∈ D, p.asIdeal
  have hI : ∀ p ∈ D, I ≤ p.asIdeal := fun p hp => Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hp)
  have mx := v.isMaximal
  have c1 : IsCoprime (Ideal.span {(4 : 𝓞 F.K)} * I) (v.asIdeal ^ 2) := by
    refine IsCoprime.pow_right (IsCoprime.mul_left ?_ (IsCoprime.prod_left fun p hp =>
      p.isCoprime_of_ne v fun e => hD (e ▸ hp)))
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    have := mx.eq_of_le h le_sup_right
    have : (2 : 𝓞 F.K) ^ 2 ∈ v.asIdeal := by
      rw [this]; exact Ideal.mem_sup_left (Ideal.subset_span (by norm_num))
    exact h2 (by simpa [Dv] using v.isPrime.mem_of_pow_mem 2 this)
  obtain ⟨x, hx, y, hy, e⟩ := Ideal.isCoprime_iff_exists.1 c1
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hx
  obtain ⟨π, p1, p2⟩ := Ideal.exists_mem_pow_notMem_pow_succ v.asIdeal v.ne_bot v.isPrime.ne_top 1
  rw [pow_one] at p1
  let n := Ideal.absNorm (I * v.asIdeal ^ 2)
  have n0 : n ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 (mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun p _ => p.ne_bot) (pow_ne_zero _ v.ne_bot))
  have nm : (n : 𝓞 F.K) ∈ I * v.asIdeal ^ 2 := Ideal.absNorm_mem _
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ φ : F.K →+* ℂ, ‖φ (((π - 1) * z : 𝓞 F.K) : F.K)‖)
  have key : 1 + 4 * ((π - 1) * z + N * n) - π ∈ v.asIdeal ^ 2 := by
    rw [show 1 + 4 * ((π - 1) * z + N * n) - π = (1 - π) * y + 4 * N * (n : 𝓞 F.K) by
      linear_combination (π - 1) * e]
    exact add_mem (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ (Ideal.mul_le_inf nm).2)
  refine ⟨(π - 1) * z + N * n, fun p hp => hI p hp (add_mem (I.mul_mem_left _ hz)
    (I.mul_mem_left _ (Ideal.mul_le_inf nm).1)), ?_, fun h => p2 ?_, fun φ => ?_⟩
  · simpa using add_mem (Ideal.pow_le_self two_ne_zero key) p1
  · simpa using sub_mem h key
  · have a := Finset.single_le_sum (f := fun φ : F.K →+* ℂ => ‖φ (((π - 1) * z : 𝓞 F.K) : F.K)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ φ)
    have b := (abs_le.1 (Complex.abs_re_le_norm (φ (((π - 1) * z : 𝓞 F.K) : F.K)))).1
    have e : φ (((π - 1) * z + N * n : 𝓞 F.K) : F.K)
        = φ (((π - 1) * z : 𝓞 F.K) : F.K) + ((N * n : ℕ) : ℂ) := by simp
    have c : (N : ℝ) ≤ (N * n : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)
    rw [e, Complex.add_re, Complex.natCast_re]; linarith

theorem real_root {z c : ℂ} (e : z * z = z + c) (h : c.im = 0) (h' : 0 < c.re) :
    starRingEnd ℂ z = z := by
  rw [Complex.conj_eq_iff_im]
  have a := congrArg Complex.re e; have b := congrArg Complex.im e
  simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, h] at a b
  by_contra n
  have : z.re = 1 / 2 := by
    have : z.im * (2 * z.re - 1) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left n; linarith
  rw [this] at a; nlinarith [sq_nonneg z.im]

theorem adj (L : TotallyRealSubfield) {θ : Om} (c : L.K) (e : θ * θ = θ + c) (hc : ∀ φ : L.K →+* ℂ, 0 < (φ c).re) :
    ∃ L' : TotallyRealSubfield, L'.K = L.K ⊔ ℚ⟮θ⟯ := by
  have := L.fd; have := L.tr
  have : FiniteDimensional ℚ ℚ⟮θ⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral θ)
  refine ⟨⟨L.K ⊔ ℚ⟮θ⟯, inferInstance, ⟨fun w => ?_⟩⟩, rfl⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  set φ := w.embedding
  let i : L.K →+* ↥(L.K ⊔ ℚ⟮θ⟯) := (IntermediateField.inclusion le_sup_left).toRingHom
  have re : ∀ x, starRingEnd ℂ (φ (i x)) = φ (i x) := fun x =>
    RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal
      (φ.comp i))) x
  let t : ↥(L.K ⊔ ℚ⟮θ⟯) := ⟨θ, (le_sup_right : ℚ⟮θ⟯ ≤ _) (mem_adjoin_simple_self ℚ θ)⟩
  have et : t * t = t + i c := Subtype.ext e
  have rt : starRingEnd ℂ (φ t) = φ t := real_root (c := φ (i c)) (by rw [← map_mul, et, map_add])
    (Complex.conj_eq_iff_im.1 (re c)) (hc (φ.comp i))
  ext x
  obtain ⟨u, hu, v, hv, e⟩ := repr_quad c.2 e x.2
  have : x = i ⟨u, hu⟩ + i ⟨v, hv⟩ * t := Subtype.ext e
  rw [ComplexEmbedding.conjugate_coe_eq, this, map_add, map_mul, map_add, map_mul, re, re, rt]

theorem quad (h : F ≤ K) (D B : Finset (TotallyRealFieldFinitePlace F)) : ∃ (F' K' : TotallyRealSubfield) (hF : F ≤ F')
    (hK : K ≤ K') (_ : F' ≤ K'), K'.K = K.K ⊔ F'.K ∧ rk F F' = 2 ∧ rk K K' = 2 ∧
    (∀ v', finitePlaceBelow hF v' ∈ D → deg hF (.inl v') = 1) ∧
    (∀ w', finitePlaceBelow h (finitePlaceBelow hK w') ∈ D → deg hK (.inl w') = 1) ∧
    ∃ v₁ ∉ B, (∀ v', finitePlaceBelow hF v' = v₁ → placeRamificationIdx hF v' = 2) ∧
      ∀ w', finitePlaceBelow h (finitePlaceBelow hK w') = v₁ → placeRamificationIdx hK w' = 2 := by
  have := infinite_FP F
  obtain ⟨v, hv⟩ := ((((unram h).image (finitePlaceBelow h)).union (finite_liesOverRationalPrime F 2 two_ne_zero)).union
    (D.finite_toSet.union B.finite_toSet)).exists_notMem
  simp only [Set.mem_union, not_or, Finset.mem_coe, Set.mem_image, not_exists, not_and] at hv
  obtain ⟨⟨v1, v2⟩, v3, v4⟩ := hv
  obtain ⟨c, c1, c2, c3, c4⟩ := exists_c D v v3 v2
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root (k := Om)
    (Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C ((c : F.K) : Om))) (by
      rw [show Polynomial.degree _ = 2 by compute_degree!]; norm_num)
  have e : θ * θ = θ + (c : F.K) := by
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C] at hθ
    linear_combination hθ
  have e' : θ * θ = θ + (oi h c : K.K) := e
  obtain ⟨F', gF⟩ := adj F c e c4
  obtain ⟨K', gK⟩ := adj K (oi h c : K.K) e' fun φ => c4 (φ.comp (incl h))
  have hF : F ≤ F' := show F.K ≤ F'.K from gF ▸ le_sup_left
  have hK : K ≤ K' := show K.K ≤ K'.K from gK ▸ le_sup_left
  have eK : K'.K = K.K ⊔ F'.K := by
    rw [gK, gF, ← sup_assoc, sup_eq_left.2 (show F.K ≤ K.K from h)]
  have up : ∀ q, finitePlaceBelow h q = v → 1 + 4 * oi h c ∈ q.asIdeal ∧ 1 + 4 * oi h c ∉ q.asIdeal ^ 2 := by
    rintro q rfl
    have a : oi h (1 + 4 * c) = 1 + 4 * oi h c := by rw [map_add, map_mul, map_one, map_ofNat]
    refine ⟨a ▸ c2, fun b => ?_⟩
    have := two_le_eIdx h q c2 c3 (a ▸ b)
    exact v1 q (show ¬ placeRamificationIdx h q = 1 by omega) rfl
  obtain ⟨q, hq⟩ := exists_above h v
  obtain ⟨a1, a2, a3⟩ := quad_ext hF c e gF v c2 c3
  obtain ⟨b1, b2, b3⟩ := quad_ext hK (oi h c) e' gK q (up q hq).1 (up q hq).2
  exact ⟨F', K', hF, hK, show F'.K ≤ K'.K from eK ▸ le_sup_right, eK, a1, b1,
    fun w hw => a2 w (c1 _ hw), fun w hw => b2 w (c1 _ hw), v, v4,
    fun w hw => a3 w (hw ▸ c2) (hw ▸ c3), fun w hw => b3 w (up _ hw).1 (up _ hw).2⟩

theorem fieldFacts : FieldFacts := ⟨sum_deg, unram, quad⟩
end SymmetricPowerDeduction.GlobalParameters₂
end
