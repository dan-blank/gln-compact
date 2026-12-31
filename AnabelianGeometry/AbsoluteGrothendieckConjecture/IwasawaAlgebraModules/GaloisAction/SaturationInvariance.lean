import AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.GaugeStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates
import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Examples.Coboundary
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.AffineRepresentation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules

namespace AbsoluteGrothendieck.IwasawaAlgebraModules.JetGaloisAction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
  AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)}

theorem omega_eq_binomialPow_sub_one (n : ℕ) (i : Fin h) : om p h n i = onePlusXPadicPow p i ((p ^ n : ℕ) : ℤ_[p]) - 1 := by
  rw [om, binomialPower_natCast]

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.JetGaloisAction
