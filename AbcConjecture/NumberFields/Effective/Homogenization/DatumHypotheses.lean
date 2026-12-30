import AbcConjecture.NumberFields.Effective.Homogenization.StatementDatum

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations MvPolynomial

namespace HomogenisedDatumHypotheses

theorem cast_homogenisationWeight_eq (n k : ℕ) : (homogenizationDegree n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [homogenizationDegree]

theorem kap_le {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : kap n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold kap
  rw [Nat.ceil_le, cast_homogenisationWeight_eq]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

end HomogenisedDatumHypotheses

end AbcNumberFields.E.Homog
