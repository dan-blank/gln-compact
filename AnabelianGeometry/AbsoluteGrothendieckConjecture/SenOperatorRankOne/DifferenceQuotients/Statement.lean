import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules

namespace AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

def natPowersApproximate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ a b : ℤ_[p], ‖a - 1‖ ≤ (p : ℝ)⁻¹ → ‖b - 1‖ ≤ ‖a - 1‖ →
    ∀ L : ℕ, ∃ x : ℕ, ‖b - a ^ x‖ ≤ ‖a - 1‖ * ((p : ℝ) ^ L)⁻¹

end

end AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients
