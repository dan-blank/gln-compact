import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.JetRelations

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt MvPowerSeries Filter Topology
  Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Vec

variable {N : Type} [Fintype N] [DecidableEq N]

theorem norm_mulVec_le_sum_norm_mul₂ (A : Matrix N N ℂ_[p]) (y : N → ℂ_[p]) (B : ℝ) (hB : ∀ j, ‖y j‖ ≤ B)
    (i : N) : ‖(A *ᵥ y) i‖ ≤ (∑ j, ‖A i j‖) * B := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB j) (norm_nonneg _)

end Vec

end

end AbsoluteGrothendieck.SenDataFromTilt.J
