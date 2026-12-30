module

public import AbcConjecture.NumberFields.Foundations.Statement

@[expose] public section

namespace AbcCons

open NumberField Polynomial AbcVojtaHyperbolicity InfinitePlace

open scoped Classical in
private lemma prod_pow_mult_eq_prod_embeddings {K : Type} [Field K] [NumberField K] {M : Type}
    [CommMonoid M] (f : InfinitePlace K → M) :
    ∏ v : InfinitePlace K, f v ^ v.mult = ∏ φ : K →+* ℂ, f (mk φ) := by
  rw [← Finset.prod_fiberwise Finset.univ (fun φ => mk φ) (fun φ => f (mk φ))]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const,
    card_filter_mk_eq]

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open scoped Classical in
private lemma prod_embeddings_comp {M : Type} [CommMonoid M] (g : (F →+* ℂ) → M) :
    ∏ ψ : L →+* ℂ, g (ψ.comp (algebraMap F L)) = (∏ φ : F →+* ℂ, g φ) ^ Module.finrank F L := by
  rw [← Finset.prod_fiberwise Finset.univ (fun ψ : L →+* ℂ => ψ.comp (algebraMap F L)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun φ _ => ?_
  rw [Finset.prod_congr rfl (fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2]), Finset.prod_const]
  congr 1
  let : Algebra F ℂ := φ.toAlgebra
  rw [← AlgHom.card F L ℂ, ← Finset.card_univ]
  refine (Finset.card_nbij AlgHom.toRingHom (fun σ _ => ?_) AlgHom.coe_ringHom_injective.injOn
    (fun ψ hψ => ?_)).symm
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    ext c
    simp [RingHom.algebraMap_toAlgebra]
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hψ
    exact ⟨⟨ψ, fun c => by simp [RingHom.algebraMap_toAlgebra, ← hψ]⟩, by simp, rfl⟩

private lemma prod_infinitePlace_comap {M : Type} [CommMonoid M] (f : InfinitePlace F → M) :
    ∏ w : InfinitePlace L, f (w.comap (algebraMap F L)) ^ w.mult =
      (∏ v : InfinitePlace F, f v ^ v.mult) ^ Module.finrank F L := by
  rw [prod_pow_mult_eq_prod_embeddings (fun w : InfinitePlace L => f (w.comap (algebraMap F L))),
    prod_pow_mult_eq_prod_embeddings f]
  simp_rw [comap_mk]
  exact prod_embeddings_comp (fun φ => f (mk φ))

private lemma mulHeight_mul_absNorm {K : Type} [Field K] [NumberField K] (z : Fin 2 → 𝓞 K)
    (hz : (fun i => (z i : K)) ≠ 0) :
    Height.mulHeight (fun i => (z i : K)) * (Ideal.span (Set.range z)).absNorm =
      ∏ v : InfinitePlace K, (⨆ i, v (z i)) ^ v.mult := by
  have hz' : z ≠ 0 := fun h => hz (by ext i; simp [h])
  rw [NumberField.mulHeight_eq hz, mul_assoc, mul_comm (∏ᶠ v : FinitePlace K, _),
    absNorm_mul_finprod_finitePlace_eq_one hz', mul_one]

private lemma mulHeight₁_algebraMap (x : F) :
    Height.mulHeight₁ (algebraMap F L x) = Height.mulHeight₁ x ^ Module.finrank F L := by
  obtain ⟨n, hn, a, ha, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  set y : Fin 2 → 𝓞 F := ![a, (n : 𝓞 F)] with hy
  set y' : Fin 2 → 𝓞 L := fun i => algebraMap (𝓞 F) (𝓞 L) (y i) with hy'
  have hcoe : ∀ i, ((y' i : 𝓞 L) : L) = algebraMap F L (y i : F) := fun _ => rfl
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hF : Height.mulHeight₁ x = Height.mulHeight (fun i => (y i : F)) := by
    rw [Height.mulHeight₁_eq_mulHeight, ← Height.mulHeight_smul_eq_mulHeight _ hnF]
    congr 1
    ext i
    fin_cases i <;> simp [hy, ha]
  have hL : Height.mulHeight₁ (algebraMap F L x) = Height.mulHeight (fun i => (y' i : L)) := by
    rw [Height.mulHeight₁_eq_mulHeight, ← Height.mulHeight_smul_eq_mulHeight _ hnL]
    congr 1
    ext i
    fin_cases i <;> simp [hcoe, hy, ← ha]
  have hyF : (fun i => (y i : F)) ≠ 0 := fun h => hnF (by simpa [hy] using congrFun h 1)
  have hyL : (fun i => (y' i : L)) ≠ 0 := fun h => hnL (by simpa [hcoe, hy] using congrFun h 1)
  have hspan : Ideal.span (Set.range y') =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hnorm : (Ideal.span (Set.range y')).absNorm =
      (Ideal.span (Set.range y)).absNorm ^ Module.finrank F L := by
    rw [hspan, Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]
  have hprod : ∏ w : InfinitePlace L, (⨆ i, w (y' i)) ^ w.mult =
      (∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult) ^ Module.finrank F L := by
    rw [← prod_infinitePlace_comap (fun v : InfinitePlace F => ⨆ i, v (y i))]
    simp_rw [hcoe, comap_apply]
  have eF := mulHeight_mul_absNorm y hyF
  have eL := mulHeight_mul_absNorm y' hyL
  have hN : ((Ideal.span (Set.range y)).absNorm : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
    intro h
    have h1 := h (y 1) (Set.mem_range_self 1)
    simp only [hy, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    exact hnF (by exact_mod_cast congrArg (fun c : 𝓞 F => (c : F)) h1)
  rw [hL, hF]
  rw [hprod, ← eF, hnorm, Nat.cast_pow, mul_pow] at eL
  exact mul_right_cancel₀ (pow_ne_zero _ hN) eL

theorem ht_algebraMap {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have hd : (Module.finrank F L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [ht, ht, Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁,
    mulHeight₁_algebraMap, Real.log_pow, ← Module.finrank_mul_finrank ℚ F L, Nat.cast_mul]
  field_simp

end AbcCons
