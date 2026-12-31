import ForMathlib.LinearAlgebra.Determinant.Bounds
later_mathlib

namespace MvPolynomial

section Semiring

variable {R σ τ : Type*} [CommSemiring R]

open Classical in
theorem support_subset_finsupp_range [Fintype σ] {p : MvPolynomial σ R} {D : ℕ}
    (hD : p.totalDegree ≤ D) : p.support ⊆ Finset.univ.finsupp fun _ ↦ Finset.range (D + 1) :=
  fun _ ha ↦ Finset.mem_finsupp_iff.2 ⟨Finset.subset_univ _, fun i _ ↦
    Finset.mem_range_succ_iff.2 <|
      (p.monomial_le_degreeOf i ha).trans ((p.degreeOf_le_totalDegree i).trans hD)⟩

theorem card_support_le_pow_of_totalDegree_le [Fintype σ] {p : MvPolynomial σ R} {D : ℕ}
    (hD : p.totalDegree ≤ D) : p.support.card ≤ (D + 1) ^ Fintype.card σ := by
  simpa using Finset.card_le_card (support_subset_finsupp_range hD)

theorem totalDegree_aeval_le_mul {S : Type*} [CommSemiring S] [Algebra R S]
    {f : σ → MvPolynomial τ S} {n : ℕ} (hf : ∀ i, (f i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * n := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun a ha ↦ ?_
  calc (algebraMap R _ (p.coeff a) * ∏ i ∈ a.support, f i ^ a i).totalDegree
      ≤ ∑ i ∈ a.support, (f i ^ a i).totalDegree := by
        grw [← Algebra.smul_def, totalDegree_smul_le, totalDegree_finsetProd]
    _ ≤ ∑ i ∈ a.support, a i * n := by
        gcongr with i
        grw [totalDegree_pow, hf]
    _ ≤ p.totalDegree * n := by
        rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right n (le_totalDegree ha)

end Semiring

variable {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι (MvPolynomial σ R)} {D : ι → ℕ}

end MvPolynomial
