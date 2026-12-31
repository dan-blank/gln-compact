import Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.SeparatingDirection
import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Functoriality.SmallRank.Statements.SatoTate.Chambers
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentSliceTopTerm
variable {n : ℕ}

instance instInfiniteUnitAddCircle : Infinite UnitAddCircle := by
  refine Infinite.of_injective (fun k : ℕ => ((1 / ((k : ℝ) + 2) : ℝ) : UnitAddCircle)) fun k l h => ?_
  have hb : ∀ k : ℕ, |1 / ((k : ℝ) + 2)| ≤ |(1 : ℝ)| / 2 := fun k => by
    rw [abs_one, abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have h1 := (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) (x := 1 / ((k : ℝ) + 2)) one_ne_zero).2 (hb k)
  have h2 := (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) (x := 1 / ((l : ℝ) + 2)) one_ne_zero).2 (hb l)
  have h3 : |1 / ((k : ℝ) + 2)| = |1 / ((l : ℝ) + 2)| := by
    rw [← h1, ← h2]; exact congrArg _ h
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at h3
  field_simp at h3
  exact_mod_cast (by linarith : (k : ℝ) = l)

end LaurentSliceTopTerm
end SchurFunctorLifts
end
end
