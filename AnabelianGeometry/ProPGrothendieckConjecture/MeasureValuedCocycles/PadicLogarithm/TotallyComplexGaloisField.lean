import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]

theorem norm_prime_padicComplex_lt_one₄ : ‖(p : ℂ_[p])‖ < 1 := by
  have := PadicComplex.norm_extends' (p := p) (p : ℚ_[p])
  have h2 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  rw [← this] at h2
  simpa using h2

theorem ap_le {K : Type} [Field K] (σ : K →+* ℂ_[p]) (x : 𝓞 K) : ‖σ x‖ ≤ 1 := by
  obtain ⟨P, hP, h⟩ := map_isIntegral_int σ x.isIntegral_coe
  let v : Valuation ℂ_[p] NNReal := NormedField.valuation
  have h2 : IsIntegral v.integer (σ x) := ⟨P.map (Int.castRingHom _), hP.map _, by
    rw [Polynomial.eval₂_map, RingHom.ext_int ((algebraMap v.integer ℂ_[p]).comp (Int.castRingHom _)) (Int.castRingHom _)]; exact h⟩
  have := (Valuation.integer.integers v).mem_of_integral h2
  exact_mod_cast this

theorem ap_one {K : Type} [Field K] (σ : K →+* ℂ_[p]) (x y : 𝓞 K) (h : x + p * y = 1) : ‖σ x‖ = 1 := by
  have h1 : σ x + p * σ y = 1 := by
    have := congrArg (fun z : 𝓞 K => σ (z : K)) h
    simpa using this
  have h2 : ‖(p : ℂ_[p]) * σ y‖ < 1 := by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) norm_prime_padicComplex_lt_one₄ (ap_le σ y)
  have h3 := IsUltrametricDist.norm_add_le_max (σ x) (p * σ y)
  rw [h1, norm_one] at h3
  rcases le_max_iff.1 h3 with h4 | h4
  · exact le_antisymm (ap_le σ x) h4
  · exact absurd h4 (not_le.2 h2)

theorem coprime_span_singleton_iff_norm_embedding_eq_one {K : Type} [Field K] [NumberField K] (x : 𝓞 K) : IsNonzeroCoprimeIdeal p (Ideal.span {x}) ↔ ∀ σ : K →+* ℂ_[p], ‖σ x‖ = 1 := by
  constructor
  · rintro ⟨-, h⟩ σ
    obtain ⟨a, b, hab⟩ := (Ideal.isCoprime_span_singleton_iff _ _).1 (Ideal.isCoprime_iff_sup_eq.2 h)
    have h1 := ap_one σ (a * x) b (by rw [← hab]; ring)
    have h2 : ‖σ a‖ * ‖σ x‖ = 1 := by rw [← norm_mul, ← map_mul]; exact h1
    have h3 := ap_le σ a
    have h4 := ap_le σ x
    nlinarith [norm_nonneg (σ a), norm_nonneg (σ x)]
  · intro h
    have h1 : ‖((Algebra.norm ℤ x : ℤ) : ℂ_[p])‖ = 1 := by
      have := Algebra.norm_eq_prod_embeddings ℚ ℂ_[p] (x : K)
      rw [← Algebra.coe_norm_int, eq_ratCast, Rat.cast_intCast] at this
      rw [this, norm_prod]
      exact Finset.prod_eq_one fun σ _ => h σ.toRingHom
    have h2 : ¬ (p : ℤ) ∣ Algebra.norm ℤ x := by
      rintro ⟨k, hk⟩
      rw [hk, Int.cast_mul, norm_mul, Int.cast_natCast] at h1
      exact absurd h1 (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) norm_prime_padicComplex_lt_one₄ (IsUltrametricDist.norm_intCast_le_one _ _)).ne
    have h3 : Nat.Coprime (Ideal.absNorm (Ideal.span {x})) p := by
      rw [Ideal.absNorm_span_singleton, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Fact.out]
      exact fun h => h2 (Int.natCast_dvd.2 h)
    refine ⟨?_, ?_⟩
    · intro h0
      rw [Ideal.span_singleton_eq_bot] at h0
      apply h2
      rw [h0, Algebra.norm_zero]; exact dvd_zero _
    · obtain ⟨a, b, hab⟩ := Nat.Coprime.cast (R := 𝓞 K) h3
      rw [Ideal.eq_top_iff_one, ← hab]
      exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _)) (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem padicLog_one {lg : ℂ_[p] → ℂ_[p]} (h : IsPadicLogOnNormOne lg) : lg 1 = 0 := by
  have := h.1 1 1 norm_one norm_one
  simpa using this

theorem padicLog_prod {lg : ℂ_[p] → ℂ_[p]} (h : IsPadicLogOnNormOne lg) {ι : Type} (s : Finset ι) (u : ι → ℂ_[p]) (hu : ∀ i, ‖u i‖ = 1) :
    lg (∏ i ∈ s, u i) = ∑ i ∈ s, lg (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using padicLog_one h
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, h.1 _ _ (hu a) (by rw [norm_prod]; simp [hu]), ih]

theorem padicLog_zpow {lg : ℂ_[p] → ℂ_[p]} (h : IsPadicLogOnNormOne lg) (u : ℂ_[p]) (hu : ‖u‖ = 1) (n : ℤ) : lg (u ^ n) = n * lg u := by
  have h0 : u ≠ 0 := by rintro rfl; simp at hu
  have key : ∀ m : ℤ, lg (u ^ (m + 1)) = lg (u ^ m) + lg u := fun m => by
    rw [zpow_add_one₀ h0, h.1 _ _ (by simp [norm_zpow, hu]) hu]
  induction n using Int.induction_on with
  | zero => simpa using padicLog_one h
  | succ n ih => rw [key, ih]; push_cast; ring
  | pred n ih =>
    have := key (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    push_cast at this ⊢
    linear_combination -this

section
variable {K : Type} [Field K] [NumberField K]
theorem idealExtension_mul {A : Type} [CommGroup A] (d : Ideal (𝓞 K) → A) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    om d (I * J) = om d I * om d J := by
  unfold om
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.map_add, Multiset.prod_add]

omit [Fact p.Prime] in
theorem idealExtension_congr_of_coprime {A : Type} [CommGroup A] (d d' : Ideal (𝓞 K) → A) (h : ∀ q : Ideal (𝓞 K), q.IsMaximal → (p : 𝓞 K) ∉ q → d q = d' q)
    (I : Ideal (𝓞 K)) (hI : IsNonzeroCoprimeIdeal p I) : om d I = om d' I := by
  unfold om
  congr 1
  refine Multiset.map_congr rfl fun q hq => ?_
  have h1 := UniqueFactorizationMonoid.prime_of_normalized_factor q hq
  have h2 := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)
  have h3 : q.IsMaximal := (Ideal.isPrime_of_prime h1).isMaximal h1.ne_zero
  refine h q h3 fun hp => h3.ne_top (top_le_iff.1 ?_)
  rw [← hI.2]
  exact sup_le h2 ((Ideal.span_singleton_le_iff_mem _).2 hp)

end

end ProPGrothendieck.MeasureValuedCocycles
