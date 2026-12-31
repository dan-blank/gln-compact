import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialComposition.Composition

namespace AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem iota_norm (x : ℤ_[p]) : ‖(rankOneBaseCp p).ι x‖ = ‖x‖ := by
  show ‖(AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq ((x : ℤ_[p]) : ℚ_[p])‖ = _
  rw [(AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq_norm, PadicInt.norm_def]

theorem norm_rankOneBaseCp_coe_le_one (x : ℤ_[p]) : ‖(rankOneBaseCp p).ι x‖ ≤ 1 := by
  rw [iota_norm]; exact PadicInt.norm_le_one x

end

end AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients
