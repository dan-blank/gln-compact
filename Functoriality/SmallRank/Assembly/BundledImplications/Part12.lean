import Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Functoriality.SmallRank.Assembly.BundledImplications.Part04
import Functoriality.SmallRank.Assembly.BundledImplications.Part10
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
namespace DefiniteGroupConsequences
variable (h : UnitOrbitalIntegralBasics) (f : UnitaryFundamentalLemma) (c : RationalClassesInAdelicClass) (s : TwistedSpectralExpansion)
include h f c s
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.in1 : SpectralInputs := ⟨in0 h, hL0, transfer_properties, sEP, bOX, hCT, euler, localTraceProperties_holds, iND, pOS, fR0, gPK, gD, mu, unitaryEllipticCount_of_orbitalBasics h c, trans h f,
  hPK (in0 h) hL0 localTraceProperties_holds (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1).smo (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1).glob RankinSelbergTheory.Main.ms RankinSelbergTheory.Main.h2 s, sYS (in0 h) hL0 sEP (twistedEllipticCount_of_orbitalBasics h), (BundledImplications.L.BundledGaloisRepImplications.strongMultiplicityOneSplit_holds₃ hGA1), (BundledImplications.L.BundledGaloisRepImplications.twistAux₂ hGA1),
  (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1).glob, SimpleTraceFormula.supercuspidalCoefficients_holds⟩
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.key : Key := kEY ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.in1 hGA1) h f c s)
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.up : Up := uP ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.in1 hGA1) h f c s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.key hGA1) h f c s)
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.down : Down := descentOfInputs_holds ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.in1 hGA1) h f c s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.key hGA1) h f c s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.up hGA1) h f c s) (seed (in0 h))
end DefiniteGroupConsequences
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
namespace SpectralExpansionConsequences
variable (s : TwistedSpectralExpansion)
include s
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.up : Up := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.up hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.down : Down := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.down hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
end SpectralExpansionConsequences
end UnitaryTraceFormula
end
