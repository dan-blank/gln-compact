import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.SharpReduction

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem smul_padicIntReduction (Cb : Type) [Field Cb] [CharP Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (σ : baseGaloisGroup p) (x : ℤ_[p]) : σ • padicIntReduction p Cb x = padicIntReduction p Cb x := by
  rw [padicIntReduction_eq_toZMod_val]
  exact map_natCast (MulSemiringAction.toRingHom (baseGaloisGroup p) Cb σ) _

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
