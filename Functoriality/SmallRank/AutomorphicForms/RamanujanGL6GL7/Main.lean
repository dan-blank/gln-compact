import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.AbstractStatement
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.PowerSumInequality
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.PureCaseMultisets
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.PhragmenLindelof
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.TwoLevelExponent
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.CuspFormStatement
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.RankinSelberg
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.TemperednessLemmas
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Functoriality.SmallRank.LFunctions.Asai.TensorProductMain
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.TemperednessLemmas
import Functoriality.SmallRank.Statements.Ramanujan.SolubleAndSelfTwist
import Functoriality.SmallRank.LFunctions.Asai.FieldModels
import Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.ArchimedeanEmbedding
import Functoriality.SmallRank.Assembly.SolubleTransfers.ArtinAndTensorProducts
import Functoriality.SmallRank.Assembly.CuspForms.Main
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.Analysis
import Functoriality.SmallRank.AutomorphicForms.SatoTate.PrimeNumberTheorems
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.DualFunctionSupport
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GammaFactorShape
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.CongruenceSubgroups
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GlobalStatement
import Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.NineEulerProducts
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.SquareIntegrableCoefficients
namespace CyclicBaseChange
namespace RamanujanGL6
theorem mA : MeanA := meanA ordC (ordI ordC) jM
theorem mB : MeanB := meanB ordC (ordI ordC) jM
theorem tR : TopR := topR meanC mA p7
theorem c6 : AbstractTemperednessRankSix := abstractTemperednessRankSix_of (shape tR) (noPure meanC mA mB div3 (p4 z4) (p5 z4) (str6 ordC meanC mA tR))
theorem c7 : AbstractTemperednessRankSeven := abstractTemperednessRankSeven_of meanC mA mB p7 (shape tR) (str7 meanC mA p7 tR)
end RamanujanGL6
end CyclicBaseChange
namespace CyclicBaseChange
namespace L
theorem lc : CuspidalClassCharacterExponents := locC gamF ordB lvlN
theorem lp : CuspidalPairExponentBound := locP gamF ordB lvlA (lvlL ordB) lvlN lc
theorem ls : GenericFixedVectorLevelBound := locS gamF ordB lvlA (lvlL ordB) lvlN lc
end L
end CyclicBaseChange
