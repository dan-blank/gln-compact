import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Assembly
import Functoriality.SmallRank.GaloisRepresentations.Patching.Main02
namespace TotallyRealModularity
theorem lift2_holds : Lift2 := RankTwoModularityLifting.lift2 RankTwoModularityLifting.inputs
theorem modFld : ModularityTotallyRealSubfields := modF setup lift2_holds
end TotallyRealModularity
