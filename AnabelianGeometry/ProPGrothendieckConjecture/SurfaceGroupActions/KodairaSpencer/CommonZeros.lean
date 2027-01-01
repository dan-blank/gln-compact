import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.RankOne

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Polynomial
open scoped Pointwise
theorem exp_upper_nilpotent_fin_two (p : ℕ) [Fact p.Prime] {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A] (x : A) : NormedSpace.exp (!![0, x; 0, 0] : Matrix (Fin 2) (Fin 2) A) = !![1, x; 0, 1] := by
  have N2 : (!![0, x; 0, 0] : Matrix (Fin 2) (Fin 2) A) ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  rw [NormedSpace.exp_eq_tsum ℚ_[p]]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) fun n hn => ?_]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Finset.sum_range_succ]
  · rw [pow_eq_zero_of_le (by simp at hn; omega) N2, smul_zero]
end ProPGrothendieck.SurfaceActionWeightCriterion
