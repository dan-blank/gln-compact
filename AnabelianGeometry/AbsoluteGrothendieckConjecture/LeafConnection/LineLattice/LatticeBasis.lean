import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineLattice.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineLattice.PrincipalIdealLattices
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineFunctions.PrincipalIdealRing
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionLeafModule
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafForms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.ConnectionRules
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.LeafRestriction

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section

theorem nn_charZero {p : ℕ} [Fact p.Prime] {CC : Type} [Field CC] (io : ℂ_[p] →+* CC) : CharZero CC :=
  (RingHom.charZero_iff io.injective).1 inferInstance

variable (p : ℕ) [Fact p.Prime]

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
