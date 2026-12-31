import Functoriality.SmallRank.Assembly.CMFields.FromVanishingTheorem
import Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Reduction
namespace ModularityOverCMFields.Final
theorem ends : Ends := main_theorems_of_comparison UniformisedCohomology.mainThm
theorem main : Main := ends.main
theorem mainZ : HasseWeilCMField := ends.mainZ
theorem mainCond : FunctionalEquationConductorCMField := ends.mainCond
theorem auxiliaryCompatibilityDatum : EllipticLocalGlobalCompatibility := ends.auxiliaryCompatibilityDatum
theorem modLift0 : ModularityLiftingWithoutRamanujan := ends.modLift0
theorem sys : DerivedPatching.CompatibleSystemModularity.RankTwoCompatibleSystemModularityCM := ends.sys
end ModularityOverCMFields.Final
