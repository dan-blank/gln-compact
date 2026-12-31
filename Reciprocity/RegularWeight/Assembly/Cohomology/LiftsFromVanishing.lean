import Reciprocity.RegularWeight.Assembly.Cohomology.ConditionalLifts
import Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
namespace AutomorphicCohomology
theorem lifts_of_van [IwahoriModel.Rank] (hV : UnitaryVanishing.Van) : TorsionCoefficientVanishingStatement ∧ LatticeCoefficientVanishingStatement ∧ LiftG ∧ LiftAnnihilatorForm ∧ CharacteristicZeroLift ∧ LiftCW :=
  ⟨torsionCoefficientVanishingStatement_of hV, latticeCoefficientVanishingStatement_of hV IntegralDuality.finTop_holds IntegralDuality.finPres_holds,
    lifts_of hV IntegralDuality.finTop_holds IntegralDuality.finPres_holds IntegralDuality.baseCh_holds UnitaryTraceFormula.Top.galW⟩
end AutomorphicCohomology
