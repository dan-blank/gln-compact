import Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Functoriality.SmallRank.Assembly.BundledImplications.Part04
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting
open AutomorphicTensorProduct.TensorProductFromCohomology
include hGA1 in
theorem _root_.BundledImplications.L.LF.attachment_bundled : PolarisedDeformation.K.At := (BundledImplications.K.lifting_auxiliary_second_of hGA1)
include hGA1 in
theorem _root_.BundledImplications.L.LF.ind : T.CyclicStepInduction := T.cyclicStepInduction_of_baseChange_exists lifting_first_hypotheses_hold (BundledImplications.L.LF.attachment_bundled hGA1) lifting_auxiliary_third_holds lifting_auxiliary_first_holds baseChange_existence_holds
end AutomorphyLifting
end
