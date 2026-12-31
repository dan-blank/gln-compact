import Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.CoboundaryLattice
import Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.CrystallineLimit
import Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.PeriodLimit
import Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.SemisimpleLimit
import Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.SenOperatorBound
import Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.DistinctWeightsLimit

namespace PeriodModule
variable (p : ℕ) [Fact p.Prime]

theorem locPerM : Classicality.T.LocPer p :=
  locPer p (FramedDeformation.CrystallineBox.torsionCrystallineLiu_holds p) (EichlerShimuraIwahori.torsionLimitEigenvalues_holds p) (EichlerShimuraIwahori.cpT p) (EichlerShimuraIwahori.laws_holds p) (NonPolarizableAndCovers.weightSetLimit_holds p) (NonPolarizableAndCovers.senCrystallineLattices_holds p) (PhiModuleTheory.T.deRhamBasis_laws p)
end PeriodModule
