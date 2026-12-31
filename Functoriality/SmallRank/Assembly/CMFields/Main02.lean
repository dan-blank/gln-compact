import Functoriality.SmallRank.Assembly.CMFields.FromVanishingTheorem
import Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Reduction
namespace ModularityOverCMFields.Final
theorem ends : Ends := main_theorems_of_comparison UniformisedCohomology.mainThm
theorem main : Main := ends.main
theorem sys : DerivedPatching.CompatibleSystemModularity.RankTwoCompatibleSystemModularityCM := ends.sys
end ModularityOverCMFields.Final
