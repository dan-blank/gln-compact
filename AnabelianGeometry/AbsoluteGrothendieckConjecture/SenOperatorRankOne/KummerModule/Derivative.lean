import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules

namespace AbsoluteGrothendieck.SenOperatorRankOne.Inst

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology Finsupp

noncomputable section

theorem norm_rankOneBaseCp_coe {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : ‖(rankOneBaseCp p).ι x‖ = ‖x‖ :=
  ((AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq_norm _).trans PadicInt.norm_def.symm

end

end AbsoluteGrothendieck.SenOperatorRankOne.Inst
