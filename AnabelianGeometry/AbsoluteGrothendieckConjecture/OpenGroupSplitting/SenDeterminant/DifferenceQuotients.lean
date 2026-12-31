import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenDeterminant.LeibnizRule
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LeibnizRule
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BoundedDerivations

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries Filter Topology Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {r : ℝ}

local notation "𝔾" x:max => polyradiusGaussNorm (C' := ℂ_[p]) (fun _ : Fin g => r) x

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenDeterminant
