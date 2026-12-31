import ForMathlib.Field.Adjoin
import ForMathlib.Compatibility.ShortNames
import ForMathlib.Polynomial.Homogeneous.Basic
import ForMathlib.Polynomial.Multivariate.TotalDegree

namespace MvPolynomial

variable {R A ι τ : Type*} [CommRing R] [CommRing A]

noncomputable def homogenize (b : ι) (T : τ → ι) (e : ℕ) (f : MvPolynomial τ R) :
    MvPolynomial ι R :=
  ∑ i ∈ Finset.range (e + 1), X b ^ (e - i) * rename T (homogeneousComponent i f)

section Value

variable {b : ι} {T : τ → ι} {e : ℕ} {f : MvPolynomial τ R} {y : ι → A} {x : τ → A}

theorem aeval_homogenize [Algebra R A] (degree_le : f.totalDegree ≤ e)
    (hy : ∀ l, y (T l) = x l * y b) : aeval y (homogenize b T e f) = y b ^ e * aeval x f := by
  have scaled : y ∘ T = y b • x := by simp [_root_.funext_iff, hy, mul_comm]
  have components : ∑ i ∈ Finset.range (e + 1), homogeneousComponent i f = f := by
    rw [Finset.eventually_constant_sum (fun i ↦ homogeneousComponent_eq_zero i f)
      (Nat.succ_le_succ degree_le), sum_homogeneousComponent]
  calc aeval y (homogenize b T e f)
      = ∑ i ∈ Finset.range (e + 1), y b ^ e * aeval x (homogeneousComponent i f) := by
        rw [homogenize, map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [aeval_rename, scaled, (homogeneousComponent_isHomogeneous i f).aeval_smul_eq_pow_mul,
          ← mul_assoc, pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 hi)]
    _ = y b ^ e * aeval x f := by rw [← Finset.mul_sum, ← map_sum, components]

theorem eval₂_homogenize (degree_le : f.totalDegree ≤ e) (φ : R →+* A)
    (hy : ∀ l, y (T l) = x l * y b) : eval₂ φ y (homogenize b T e f) = y b ^ e * eval₂ φ x f :=
  let := φ.toAlgebra
  aeval_homogenize degree_le hy

variable {K L : Type*} [Field K] [Field L] [Algebra R K] [Algebra R L]

end Value

end MvPolynomial
