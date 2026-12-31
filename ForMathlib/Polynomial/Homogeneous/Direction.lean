import ForMathlib.Polynomial.Homogeneous.Basic
import ForMathlib.Polynomial.Homogeneous.Homogenize
later_mathlib

open Set

namespace MvPolynomial

variable {R K A ι : Type*} [CommRing R] [Field K] [CommRing A] [Algebra R A] [Algebra K A]

noncomputable def onLine (y : ι → A) (v : ι → R) : MvPolynomial ι R →ₐ[R] Polynomial A :=
  aeval fun i ↦ .C (y i) + v i • .X

@[simp]
theorem onLine_X (y : ι → A) (v : ι → R) (i : ι) :
    onLine y v (X i) = .C (y i) + v i • .X :=
  aeval_X _ _

theorem natDegree_onLine_le (y : ι → A) (v : ι → R) (P : MvPolynomial ι R) :
    (onLine y v P).natDegree ≤ P.totalDegree := by
  have degree_le : (map (algebraMap R A) P).totalDegree ≤ P.totalDegree :=
    Finset.sup_mono (support_map_subset _ P)
  simpa [onLine, aeval_map_algebraMap] using
    aeval_natDegree_le (n := 1) _ degree_le (fun i ↦ .C (y i) + v i • .X) fun _ ↦ by compute_degree

theorem IsHomogeneous.coeff_onLine (y : ι → A) (v : ι → R) {H : MvPolynomial ι R} {d : ℕ}
    (hH : H.IsHomogeneous d) : (onLine y v H).coeff d = algebraMap R A (MvPolynomial.eval v H) := by
  refine hH.induction_on_mul_X (motive := fun d H ↦
    (onLine y v H).coeff d = algebraMap R A (MvPolynomial.eval v H)) (by simp) (by simp)
    (fun _ _ _ hf hg ↦ by simp [hf, hg]) fun d H i hH ih ↦ ?_
  rw [map_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le
    ((natDegree_onLine_le y v H).trans hH.totalDegree_le) (by rw [onLine_X]; compute_degree), ih]
  simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]

end MvPolynomial
