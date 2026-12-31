import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Assembly
import Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Main
namespace TotallyRealModularity
theorem lift2_holds : Lift2 := lift2_of_supercuspidal_of_steinberg HilbertGaloisRepresentation.g1.1 HilbertGaloisRepresentation.g1.2
theorem main : Main := main_of lift2_holds
theorem modFld : ModularityTotallyRealSubfields := modF setup lift2_holds
end TotallyRealModularity
