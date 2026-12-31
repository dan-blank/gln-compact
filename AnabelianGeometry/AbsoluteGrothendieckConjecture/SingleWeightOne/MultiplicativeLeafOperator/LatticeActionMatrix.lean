import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.CocycleLemma

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem norm_single_one_le_one (i : Fin h) : ∀ k, ‖(Pi.single i (1 : ℚ_[p]) : padicRationalSpace p h) k‖ ≤ 1 := by
  intro k
  by_cases hk : k = i
  · subst hk; simp
  · rw [Pi.single_eq_of_ne hk, norm_zero]; exact zero_le_one

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
