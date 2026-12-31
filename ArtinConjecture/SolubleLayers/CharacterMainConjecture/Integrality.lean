import ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains

namespace ArtinSoluble.C.Integral
open Finset Polynomial IsLocalRing

variable {V : Type} [Fintype V] [DecidableEq V] {m n : V → ℕ}

def pl {R : Type} [CommRing R] (h : ∀ v, Matrix (Fin (m v)) (Fin (n v)) R) (I : ∀ v, Fin (m v) → Fin (n v)) : R :=
  ∏ v, ((h v).submatrix id (I v)).det

variable {Λ R R' F : Type} [CommRing Λ] [CommRing R] [CommRing R'] [Field F]

def ev (z : (∀ v, Fin (m v) → Fin (n v)) → Λ) (f : Λ →+* R) (h : ∀ v, Matrix (Fin (m v)) (Fin (n v)) R) : R :=
  ∑ I, f (z I) * pl h I

theorem isIntegral_of_height_one [IsDomain Λ] [IsNoetherianRing Λ] [IsIntegrallyClosed Λ] [Algebra Λ F]
    [FaithfulSMul Λ F] (c : F) (h : ∀ P : Ideal Λ, P.IsPrime → P.height ≤ 1 → ∃ s ∉ P, IsIntegral Λ (s • c)) :
    IsIntegral Λ c := by
  let K := FractionRing Λ
  let _ : Algebra K F := FractionRing.liftAlgebra Λ F
  have hK : IsIntegral K c := by
    obtain ⟨s, hs, hi⟩ := h ⊥ inferInstance (by simp)
    exact ((IsAlgebraic.of_smul (mem_nonZeroDivisors_of_ne_zero hs) hi.isAlgebraic).extendScalars
      (IsFractionRing.injective Λ K)).isIntegral
  have : minpoly K c ∈ lifts (algebraMap Λ K) := by
    refine (lifts_iff_coeff_lifts _).2 fun i => ?_
    obtain ⟨⟨b, a⟩, e⟩ := IsLocalization.surj (nonZeroDivisors Λ) ((minpoly K c).coeff i)
    have ha : (a : Λ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
    obtain ⟨x, rfl⟩ := CA.dvd_of_height_one (b := b) ha fun P hP h1 _ => by
      obtain ⟨s, hs, hi⟩ := h P hP h1.le
      have hs0 : algebraMap Λ K s ≠ 0 := by
        rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; rintro rfl; simp at hs
      have e2 := IsIntegrallyClosed.minpoly_smul hs0 hK
      rw [algebraMap_smul, minpoly.isIntegrallyClosed_eq_field_fractions' K hi] at e2
      have e3 := congrArg (coeff · i) e2
      simp only [coeff_map, coeff_scaleRoots] at e3 e
      refine ⟨s ^ ((minpoly K c).natDegree - i), fun h => hs (hP.mem_of_pow_mem _ h),
        (minpoly Λ (s • c)).coeff i, IsFractionRing.injective Λ K ?_⟩
      rw [map_mul, map_mul, e3, ← e, map_pow]; ring
    refine ⟨x, mul_right_cancel₀ (b := algebraMap Λ K a) (by simp) ?_⟩
    simp only at e
    rw [e, map_mul, mul_comm]
  obtain ⟨q, hq, -, hm⟩ := lifts_and_natDegree_eq_and_monic this (minpoly.monic hK)
  exact ⟨q, hm, by rw [← aeval_def, ← aeval_map_algebraMap K, hq, minpoly.aeval]⟩

variable [IsLocalRing Λ]

theorem distinguished [IsAdicComplete (maximalIdeal Λ) Λ] {q : Λ[X]} (hm : q.Monic) (hi : Irreducible q)
    (h0 : q.coeff 0 ∈ maximalIdeal Λ) : q.IsDistinguishedAt (maximalIdeal Λ) := by
  obtain ⟨f, u, H⟩ := PowerSeries.exists_isWeierstrassFactorization (g := (q : PowerSeries Λ)) fun e => by
    simpa [hm] using congrArg (PowerSeries.coeff q.natDegree) e
  have hd : f ∣ q := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    apply H.isDistinguishedAt.algEquivQuotient.injective
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨u, H.eq_mul⟩)
  rcases hi.dvd_iff.1 hd with h | h
  · refine absurd ?_ h0
    have := H.eq_mul
    rw [H.isDistinguishedAt.monic.eq_one_of_isUnit h, Polynomial.coe_one, one_mul] at this
    simpa [← this] using H.isUnit.map PowerSeries.constantCoeff
  · exact eq_of_monic_of_associated hm H.isDistinguishedAt.monic h ▸ H.isDistinguishedAt

end ArtinSoluble.C.Integral
