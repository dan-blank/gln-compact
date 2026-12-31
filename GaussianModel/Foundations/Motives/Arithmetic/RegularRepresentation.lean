import GaussianModel.Foundations.Motives.Arithmetic.Angles

noncomputable section
namespace GaussianFoundations.Motives
open Polynomial Filter
open scoped Kronecker

namespace Arithmetic

theorem eq_of_power_sums {K : Type*} [Field K] [CharZero K] {s t : Multiset K} (h : ∀ k : ℕ, (s.map (· ^ k)).sum = (t.map (· ^ k)).sum) : s = t := by
  classical
  have e (P : K[X]) : (s.map (P.eval ·)).sum = (t.map (P.eval ·)).sum := by
    induction P using Polynomial.induction_on' <;> simp_all [Multiset.sum_map_mul_left]
  ext a
  let P := ∏ b ∈ (s + t).toFinset.erase a, (X - C b)
  have c (u) (l : u ≤ s + t) : (u.map (P.eval ·)).sum = u.count a • P.eval a := Multiset.sum_map_eq_nsmul_single a fun b n m =>
    (eval_prod ..).trans (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨n, Multiset.mem_toFinset.2 (Multiset.mem_of_le l m)⟩) (by simp))
  have n : P.eval a ≠ 0 := (eval_prod ..).trans_ne (Finset.prod_ne_zero_iff.2 fun b m => by simpa [sub_eq_zero] using (Finset.ne_of_mem_erase m).symm)
  simpa [c, n] using e P

variable {R : Type*} [CommRing R] {n r : ℕ}

def tensor : Matrix (Fin n) (Fin n) R × Matrix (Fin r) (Fin r) R →* Matrix (Fin (n * r)) (Fin (n * r)) R where
  toFun A := (A.1 ⊗ₖ A.2).reindex finProdFinEquiv finProdFinEquiv
  map_one' := by simp
  map_mul' A B := by simp [Matrix.mul_kronecker_mul]

end Arithmetic

end GaussianFoundations.Motives
