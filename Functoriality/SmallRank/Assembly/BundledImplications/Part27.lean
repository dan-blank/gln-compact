import Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Functoriality.SmallRank.Assembly.BundledImplications.Part04
import Functoriality.SmallRank.Assembly.BundledImplications.Part22
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields.U
open CyclicBaseChange.T (op)
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.U.desc : DescentCompositeIrreducible := descent_of_sphericalBaseChangeExactCM ⟨(BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl, (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds⟩ (BundledImplications.K.main_theorem_of_hypothesis hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds TotallyRealModularity.chebotarevDegreeOne_holds SolubleTowers.PrescribedCharacters.art
  ModularityAssembly.cusp (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledModularity.adj hGA1) (CyclicBaseChange.bcF (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl) TotallyRealModularity.trEq' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2' (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1)
  (Z.localParameterDetOne_of (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds) (Z.inertiaTrivialSphericalOrSteinberg_of (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.K.main_theorem_of_hypothesis hGA1) Z.psU)
end ModularityOverCMFields.U
end
