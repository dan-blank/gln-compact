import AbcConjecture.NumberFields.CurveHeightBound.AffineAlgebraStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial

namespace HasWeightedDegreeLE
variable {K : Type} [Field K] {a : ℕ}

theorem add {n : ℤ} {u v : K[X][X]} (hu : HasWeightedDegreeLE a n u) (hv : HasWeightedDegreeLE a n v) : HasWeightedDegreeLE a n (u + v) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : u.coeff i = 0
  · rw [h1, zero_add] at hi ⊢; exact hv i hi
  by_cases h2 : v.coeff i = 0
  · rw [h2, add_zero] at hi ⊢; exact hu i hi
  have g1 := hu i h1
  have g2 := hv i h2
  have hm := natDegree_add_le (u.coeff i) (v.coeff i)
  rcases le_total (u.coeff i).natDegree (v.coeff i).natDegree with h | h
  · rw [max_eq_right h] at hm
    have : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (v.coeff i).natDegree := by exact_mod_cast hm
    linarith
  · rw [max_eq_left h] at hm
    have : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast hm
    linarith

theorem neg {n : ℤ} {u : K[X][X]} (hu : HasWeightedDegreeLE a n u) : HasWeightedDegreeLE a n (-u) := by
  intro i hi
  rw [coeff_neg, natDegree_neg]
  rw [coeff_neg, neg_ne_zero] at hi
  exact hu i hi

theorem sub {n : ℤ} {u v : K[X][X]} (hu : HasWeightedDegreeLE a n u) (hv : HasWeightedDegreeLE a n v) : HasWeightedDegreeLE a n (u - v) := by
  rw [sub_eq_add_neg]; exact add hu (neg hv)

end HasWeightedDegreeLE

end AbcNumberFields.D
