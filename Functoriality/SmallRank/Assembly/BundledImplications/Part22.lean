import Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Functoriality.SmallRank.Assembly.BundledImplications.Part12
import Functoriality.SmallRank.Assembly.BundledImplications.Part09
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
namespace Top
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.Top.up : Up := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.up hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.Top.down : Down := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.down hGA1) (FurtherClosedImplications.GaloisRepImplications.spec htwistedSpectral)
end Top
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
namespace ModularityAssembly
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 : WeightZeroOrTowerImplication := weightZeroImplication_of_multiplicityOne (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt : WtC := wtC (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.reI' (BundledImplications.L.BundledAutomorphicImplications.T.reRes hGA1) (CyclicBaseChange.bcF (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl)
end ModularityAssembly
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
open CyclicBaseChange.T (op)
namespace ModularityAssembly
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex : SphericalBaseChangeExactCM := exC (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.recT (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2'
end ModularityAssembly
end ModularityOverCMFields
end
