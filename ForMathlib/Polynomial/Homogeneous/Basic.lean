import ForMathlib.Compatibility02.Lemmas
later_mathlib

namespace MvPolynomial

variable {σ τ ι R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Fintype ι]
  {w : σ → ℕ} {d : ℕ} {P : MvPolynomial σ R}

theorem IsHomogeneous.induction_on_mul_X {motive : ℕ → MvPolynomial σ R → Prop}
    {n : ℕ} {f : MvPolynomial σ R} (hf : f.IsHomogeneous n)
    (zero : ∀ n, motive n 0) (const : ∀ r, motive 0 (C r))
    (add : ∀ n f g, motive n f → motive n g → motive n (f + g))
    (mul_X : ∀ n f i, f.IsHomogeneous n → motive n f → motive (n + 1) (f * X i)) :
    motive n f := by
  have monomial_case (m : σ →₀ ℕ) (r : R) : motive (m.weight 1) (monomial m r) := by
    classical
    obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective m
    induction s using Multiset.induction with
    | empty => simpa using const r
    | cons i s ih =>
      rw [← Multiset.singleton_add, add_comm, map_add, Multiset.toFinsupp_singleton]
      simpa [monomial_add_single, Finsupp.weight_single] using
        mul_X _ _ i (isWeightedHomogeneous_monomial 1 _ r rfl) ih
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => exact zero n
  | add f g _ _ hf hg => exact add n f g hf hg
  | monomial m r hm => exact hm ▸ monomial_case m r

theorem IsWeightedHomogeneous.aeval_pow_mul (hP : P.IsWeightedHomogeneous w d) (t : A) (y : σ → A) :
    aeval (fun i ↦ t ^ w i * y i) P = t ^ d * aeval y P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [← hP (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_pow,
    ← pow_mul', Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem IsHomogeneous.aeval_smul_eq_pow_mul (hP : P.IsHomogeneous d) (t : A) (x : σ → A) :
    MvPolynomial.aeval (t • x) P = t ^ d * MvPolynomial.aeval x P := by
  simpa [Pi.smul_def] using IsWeightedHomogeneous.aeval_pow_mul hP t x

end MvPolynomial
