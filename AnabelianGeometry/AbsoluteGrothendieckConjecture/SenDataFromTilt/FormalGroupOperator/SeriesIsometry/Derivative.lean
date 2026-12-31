import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.StepStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem iota_chi_sub_one (σ : baseGaloisGroup p) :
    (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) = cyclotomicCharCp p σ - 1 := by
  rw [map_sub, map_one]; rfl

theorem chi_eq_one_iff_inertiaCyclotomicChar (σ : baseGaloisGroup p) : inertiaCyclotomicCharVal p σ = 1 ↔ inertiaCyclotomicChar p σ = 1 := by
  simp only [inertiaCyclotomicCharVal, Units.val_eq_one]

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
