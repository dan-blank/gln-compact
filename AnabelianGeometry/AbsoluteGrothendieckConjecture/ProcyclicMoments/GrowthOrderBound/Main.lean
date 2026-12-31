import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthOrderBound.TensorMasses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthOrderBound.ClassesModP
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthOrderBound.WeightLowerBound
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthOrderBound.Assembly
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthOrderBound.CoefficientBound

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.O
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem o_of_o2 (h2 : CoeffModCyclotomicShiftBound p) : AbsoluteGrothendieck.ScaledProcyclicMoments.OrderOneCellMassBound p :=
  o_of_cuts p (O1 p) (O1b p) h2 (O3 p) (O4 p)

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.O
