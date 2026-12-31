import ForMathlib.Compatibility02.Zeta

namespace GeneralLemmas

scoped instance countable_mvPolynomial {σ R : Type*} [CommSemiring R] [Countable σ] [Countable R] :
    Countable (MvPolynomial σ R) := AddMonoidAlgebra.coeff_injective.countable

scoped instance finiteType_adjoin {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) [Finite s] : Algebra.FiniteType R (Algebra.adjoin R s) :=
  (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨s, s.toFinite, rfl⟩)

instance charP_valuationSubring {K : Type*} [Field K] (p : ℕ) [CharP K p] (O : ValuationSubring K) :
    CharP O p := O.subtype.charP Subtype.val_injective p

scoped instance isAlgClosure_rat_complex : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := by
  convert! algebraicClosure.isAlgClosure ℚ ℂ

theorem abs_apply {R : Type*} [Semiring R] (v : AbsoluteValue R ℝ) (x : R) : |v x| = v x :=
  abs_of_nonneg (v.nonneg x)

theorem map_sum_le_sum {ι F M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [PartialOrder N]
    [IsOrderedAddMonoid N] [FunLike F M N] [ZeroHomClass F M N] [SubadditiveHomClass F M N] (f : F)
    (s : Finset ι) (g : ι → M) : f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, f (g i) :=
  Finset.le_sum_of_subadditive f (map_zero f).le (map_add_le_add f) s g

theorem isSquare_iff_even_factorization {n : ℕ} :
    IsSquare n ↔ ∀ p : ℕ, p.Prime → Even (n.factorization p) := by
  by_cases h0 : n = 0
  · simp [h0]
  constructor
  · intro ⟨m, hmn⟩ p hp
    have hm : m ≠ 0 := mul_self_ne_zero.mp (hmn ▸ h0)
    simp [hmn, Nat.factorization_mul hm hm]
  · refine fun h ↦ ⟨n.factorization.prod fun a b ↦ a ^ (b / 2), ?_⟩
    rw [← pow_two, ← powMonoidHom_apply, map_finsuppProd]
    nth_rw 1 [← Nat.prod_factorization_pow_eq_self h0]
    refine Finsupp.prod_congr fun p hp ↦ ?_
    rw [powMonoidHom_apply, ← pow_mul,
      Nat.div_two_mul_two_of_even (h p (Nat.prime_of_mem_primeFactors hp))]

open NumberField in
theorem house_pow {K : Type*} [Field K] [NumberField K] (α : K) (i : ℕ) :
    house (α ^ i) = house α ^ i := by
  simp only [house_eq_sup', map_pow, nnnorm_pow, ← NNReal.coe_pow, NNReal.coe_inj]
  exact (Finset.apply_sup'_eq_sup'_comp _ (· ^ i) (pow_left_mono i).map_sup).symm

open PowerSeries in
theorem constantCoeff_subst_of_constantCoeff_zero {R S τ : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {a : MvPowerSeries τ S} (ha : a.constantCoeff = 0) (f : PowerSeries R) :
    MvPowerSeries.constantCoeff (subst a f) = algebraMap R S f.constantCoeff := by
  rw [constantCoeff_subst (HasSubst.of_constantCoeff_zero ha),
    finsum_eq_single _ 0 (fun d hd ↦ by rw [map_pow, ha, zero_pow hd, smul_zero])]
  simp [Algebra.algebraMap_eq_smul_one, coeff_zero_eq_constantCoeff_apply]

end GeneralLemmas
