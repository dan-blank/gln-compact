import Functoriality.SmallRank.Assembly.ClosedImplications.Part08
import Functoriality.SmallRank.Assembly.ClosedImplications.Part09
import Functoriality.SmallRank.Assembly.ClosedImplications.Part10
import Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Functoriality.SmallRank.Assembly.ClosedImplications.Part16
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
include htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.spec : TwistedSpectralExpansion := spec_of htwistedSpectral
namespace Top
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.Top.in1 : SpectralInputs := (FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.in1 hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.Top.up : Up := (FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.up hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.Top.down : Down := (FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.down hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.Top.galW : WeakGaloisRepresentationsOfCuspForms := (FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galW hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.Top.galoisTotallyRealSelfDual_holds₃ : GaloisTotallyRealSelfDual := (FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galoisTotallyRealSelfDual_holds₂ hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
end Top
end UnitaryTraceFormula
end
