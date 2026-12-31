import ForMathlib.Valuation.Congruence

open Polynomial

namespace Valuation

variable {R A Γ σ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ] (v : Valuation A Γ)

theorem map_eval_le_pow {p : A[X]} {n : ℕ} (hp : ∀ j, v (p.coeff j) ≤ 1)
    (degree_le : p.natDegree ≤ n)
    (y : A) : v (p.eval y) ≤ max 1 (v y) ^ n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le degree_le)]
  refine v.map_sum_le fun j hj ↦ ?_
  grw [map_mul, map_pow, hp, one_mul, le_max_right 1 (v y)]
  exact pow_le_pow_right₀ (le_max_left ..) (Finset.mem_range_succ_iff.1 hj)

variable [CommRing R] [Algebra R A]

theorem map_aeval_le_mul_pow {P : MvPolynomial σ R} {M γ : Γ} {d : ℕ} {x : σ → A}
    (bound : ∀ ν, v (algebraMap R A (P.coeff ν)) ≤ M) (one_le : 1 ≤ γ) (hx : ∀ i, v (x i) ≤ γ)
    (degree_le : P.totalDegree ≤ d) : v (MvPolynomial.aeval x P) ≤ M * γ ^ d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine v.map_sum_le fun ν hν ↦ ?_
  simp only [map_mul, map_prod, map_pow]
  grw [bound, hx, Finset.prod_pow_eq_pow_sum, ← degree_le, ← MvPolynomial.le_totalDegree hν]
  exacts [le_rfl, fun _ _ ↦ zero_le]

theorem map_aeval_le {P : MvPolynomial σ R} {M : Γ}
    (bound : ∀ d, v (algebraMap R A (P.coeff d)) ≤ M) {x : σ → A} (hx : ∀ i, v (x i) ≤ 1) :
    v (MvPolynomial.aeval x P) ≤ M := by
  simpa using v.map_aeval_le_mul_pow bound le_rfl hx le_rfl

end Valuation

namespace ValuationSubring

variable {K : Type*} [Field K]

theorem map_mem_of_isIntegral {R A L : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Field L] (O : ValuationSubring L) (f : A →+* L)
    (mem : ∀ r, f (algebraMap R A r) ∈ O) {x : A} (hx : IsIntegral R x) : f x ∈ O := by
  let φ : R →+* O := (f.comp (algebraMap R A)).codRestrict O mem
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.map_of_comp_eq φ f rfl)
  exact hy ▸ y.2

theorem mem_of_isIntegral_comap {F : Type*} [Field F] [Algebra F K] {O : ValuationSubring K} {x : K}
    (hx : IsIntegral (O.comap (algebraMap F K)) x) : x ∈ O :=
  O.map_mem_of_isIntegral (.id K) (fun c : O.comap (algebraMap F K) ↦ c.2) hx

end ValuationSubring
