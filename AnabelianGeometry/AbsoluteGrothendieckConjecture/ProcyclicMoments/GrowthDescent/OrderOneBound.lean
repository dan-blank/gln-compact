import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.KernelSubgroupChart
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.OrderOneOnLattice
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrbitBound.Main

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
variable (p : ℕ) [Fact p.Prime]

theorem p1_of_orbit (hO : FreeCellOrbitBound p) : P1_Cut p :=
  p1_of p (latticeOrderOneBound_holds p) (groupOrbitBound_of_adaptedBasis p (basis_of p (AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.adaptedFormMatrix_holds p)) (chartSubgroupConstruction_holds p) hO)

end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
