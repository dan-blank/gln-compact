import ForMathlib.LinearAlgebra.SmallEntries.EntryBound
import ForMathlib.LinearAlgebra.Determinant.MaximalMinors
import ForMathlib.LinearAlgebra.Integral.IntegerMatrix
import ForMathlib.LinearAlgebra.Rank.Basic
import ForMathlib.LinearAlgebra.Determinant.Bounds
import ForMathlib.Elimination.DegreeHeightBounds

theorem Int.natAbs_le_iff_abs_cast_le {a : ℤ} {b : ℕ} : a.natAbs ≤ b ↔ |(a : ℝ)| ≤ b := by
  rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs, Int.cast_abs]

namespace Matrix

variable {ι : Type*} [Fintype ι] {σ : GrowthScale} {s : ℕ}

variable [DecidableEq ι]

theorem _root_.GrowthScale.abs_det_le {A : Matrix ι ι ℝ} (card_le : Fintype.card ι ≤ σ.dim s)
    (hA : ∀ i j, |A i j| ≤ σ s) : |A.det| ≤ σ (s + 2) :=
  calc |A.det| ≤ ((Fintype.card ι).factorial * σ s ^ Fintype.card ι : ℕ) := by
        simpa using det_le (abv := AbsoluteValue.abs) hA
    _ ≤ σ (s + 2) := σ.cast_le (by small)

theorem _root_.GrowthScale.abs_adjugate_le {A : Matrix ι ι ℝ} (card_le : Fintype.card ι ≤ σ.dim s)
    (hA : ∀ i j, |A i j| ≤ σ s) (i j : ι) : |A.adjugate i j| ≤ σ (s + 2) := by
  rw [adjugate_apply]
  refine σ.abs_det_le card_le fun k l => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs <;> simp [hA, σ.one_le]

omit [DecidableEq ι]

open Submodule

end Matrix
