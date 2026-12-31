import Functoriality.SmallRank.Assembly.SolubleTransfers.SolubleRadical
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FourierCoefficients
import Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.TraceDualLattice
import Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.DualLattice
import Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.HeckeCosets
import Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.SolubleImageLifting
import Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.DeligneSerreLifting
import Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FieldIsomorphismTransport
import Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.UpperHalfPlaneAction
import Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.AutomorphyCocycles
import Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.WeightRaising
import Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.CentralCharacterSign
import Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
set_option linter.style.haveILetI false
namespace SolubleTowers
open H
theorem H.raise' : Raise := raise (raiseC fourierSeriesBasicProperties_holds (hkC fourierSeriesBasicProperties_holds sA hkE) levX (finD fourierSeriesBasicProperties_holds red) (mulC_thm fourierSeriesBasicProperties_holds)
  (thE thP (thA thP) (thK thP) cycS sA sqU fourierSeriesBasicProperties_holds) (in4 fourierSeriesBasicProperties_holds sA (hkC fourierSeriesBasicProperties_holds sA hkE) levX hkE) dS) in1 (in2 hkE levX) (in3 qExp fourierSeriesBasicProperties_holds)
  (out fourierSeriesBasicProperties_holds (finD fourierSeriesBasicProperties_holds red)) infH hkE fourierSeriesBasicProperties_holds
theorem serreSoluble : SerreSoluble := serre M.automorphicTransferInputs_holds towers (liftG soluble_image_lifting) (oddC M.I) H.raise'
end SolubleTowers
