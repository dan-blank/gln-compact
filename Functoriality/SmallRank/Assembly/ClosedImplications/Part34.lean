import Functoriality.SmallRank.Assembly.ClosedImplications.Part02
import Functoriality.SmallRank.Assembly.ClosedImplications.Part04
import Functoriality.SmallRank.Assembly.ClosedImplications.Part05
import Functoriality.SmallRank.Assembly.ClosedImplications.Part06
import Functoriality.SmallRank.Assembly.ClosedImplications.Part07
import Functoriality.SmallRank.Assembly.ClosedImplications.Part11
import Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Functoriality.SmallRank.Assembly.ClosedImplications.Part16
import Functoriality.SmallRank.Assembly.ClosedImplications.Part17
import Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Functoriality.SmallRank.Assembly.ClosedImplications.Part29
import Functoriality.SmallRank.Assembly.ClosedImplications.Part33
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.ResiduallyIrreducible.IrreducibleAssembly
open TotallyRealModularity.G
include hGA1 hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.IrreducibleCase₂.IrreducibleAssembly₂.residualPotentialAutomorphyDisjoint_of_curve (c : CurveFrobeniusGenerating) : ResidualPotentialAutomorphyDisjoint := TotallyRealModularity.potAutomorphyDisjointImplication_holds DworkFamily.G.fam₂ D.mon D.dworkFibreDeterminant_holds c (D.wtOf DworkFamily.Z.stk)
  ((FurtherClosedImplications.ModularityImplications.D.seedOf hGA1) DworkFamily.Z.stk (ModusPonensForm.main_theorem_of_hypothesis hGA1) cc) (D.prime_switch_implication (FurtherClosedImplications.ModularityImplications.galGL hGA1 hSBg) (D.residual_automorphy_implication (ClosedImplications.FirstModularityImplications.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds) qCh BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂))
  (D.liftingStepReduction_holds (FurtherClosedImplications.ModularityImplications.lift1 hGA1 hSBg) ((FurtherClosedImplications.ModularityImplications.iwahoriLevelBaseChange_of hGA1) (ClosedImplications.AutomorphicImplications.tb0 hGA1)) splitAbsorbingFieldTower_holds RankTwoModularityLifting.uni)
end TotallyRealModularity.ResiduallyIrreducible.IrreducibleAssembly
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.EllipticConductor.ConductorExponentAssembly.ConductorExponentClosure
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.ConductorExponents.ConductorExponentClosure.expAll_closed (h : Hilb) (q : Quot) : ExpAll :=
  ArtinEpsilonExponent.expAll_of h q (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) (FurtherClosedImplications.ModularityImplications.auxiliaryCompatibilityDatum hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.locZ hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.locM hGA1 hCoh hSBg) TotallyRealModularity.mulZ TotallyRealModularity.potentiallyGoodReduction_holds EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ (FurtherClosedImplications.ModularityImplications.epsilonExponentSemistable_holds hGA1 hCoh hSBg) TotallyRealModularity.gm TotallyRealModularity.goodModelTransport_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.ConductorExponents.ConductorExponentClosure.upL_closed : UpL := prescribedLocalVectorsImplication_holds (TotallyRealModularity.toWeightTwoOfLowering_holds (ModusPonensForm.ConditionalTransfers.mainCoh hGA1) TotallyRealModularity.low)
end TotallyRealModularity.EllipticConductor.ConductorExponentAssembly.ConductorExponentClosure
namespace TotallyRealModularity.EllipticConductor
open ConductorExponentAssembly.ConductorExponentClosure
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainCond_of (h : Hilb) (q : Quot) : FunctionalEquationWithConductor :=
  condOf (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.epsA hGA1) (FurtherClosedImplications.ModularityImplications.locZ hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.locM hGA1 hCoh hSBg) TotallyRealModularity.cc TotallyRealModularity.gm TotallyRealModularity.goodModelTransport_holds RamanujanSelberg.tr RamanujanSelberg.mod (ModusPonensForm.ConditionalMainTheorem.parU hGA1) (ClosedImplications.FirstModularityImplications.modE hGA1) ((FurtherClosedImplications.ModularityImplications.ConductorAndLevel.ConductorExponents.ConductorExponentClosure.expAll_closed hGA1 hCoh hSBg) h q)
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.semistableModularityLevel_of_quotient (h : Hilb) (q : Quot) (n : NewVectorExistsExponentOne) : SemistableModularityLevel :=
  semistableLevelImplication_holds (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.epsA hGA1) (FurtherClosedImplications.ModularityImplications.locZ hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.locM hGA1 hCoh hSBg) TotallyRealModularity.cc TotallyRealModularity.gm TotallyRealModularity.goodModelTransport_holds RamanujanSelberg.tr RamanujanSelberg.mod (ModusPonensForm.ConditionalMainTheorem.parU hGA1) (ClosedImplications.FirstModularityImplications.modE hGA1) ((FurtherClosedImplications.ModularityImplications.ConductorAndLevel.ConductorExponents.ConductorExponentClosure.expAll_closed hGA1 hCoh hSBg) h q) n (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.ConductorExponents.ConductorExponentClosure.upL_closed hGA1)
    TotallyRealModularity.weightTwoIffInfinitesimalCharacter_holds
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainLevel_of (h : Hilb) (q : Quot) (n : CasselmanNewVectorExists) : ModularityLevelEqConductor :=
  levelOf (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.epsA hGA1) (FurtherClosedImplications.ModularityImplications.locZ hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.locM hGA1 hCoh hSBg) TotallyRealModularity.cc TotallyRealModularity.gm TotallyRealModularity.goodModelTransport_holds RamanujanSelberg.tr RamanujanSelberg.mod (ModusPonensForm.ConditionalMainTheorem.parU hGA1) (ClosedImplications.FirstModularityImplications.modE hGA1) ((FurtherClosedImplications.ModularityImplications.ConductorAndLevel.ConductorExponents.ConductorExponentClosure.expAll_closed hGA1 hCoh hSBg) h q) n (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.ConductorExponents.ConductorExponentClosure.upL_closed hGA1)
    TotallyRealModularity.weightTwoIffInfinitesimalCharacter_holds
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainCond_ofH (h : Hilb) : FunctionalEquationWithConductor := (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainCond_of hGA1 hCoh hSBg) h (quotOf ramF)
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.semistableModularityLevel_of (h : Hilb) (n : NewVectorExistsExponentOne) : SemistableModularityLevel := (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.semistableModularityLevel_of_quotient hGA1 hCoh hSBg) h (quotOf ramF) n
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainLevel_ofH (h : Hilb) (n : CasselmanNewVectorExists) : ModularityLevelEqConductor := (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainLevel_of hGA1 hCoh hSBg) h (quotOf ramF) n
end TotallyRealModularity.EllipticConductor
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.EllipticConductor
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainCond : FunctionalEquationWithConductor := (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainCond_ofH hGA1 hCoh hSBg) hilb
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.semistableModularityLevel_holds₂ : SemistableModularityLevel :=
  (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.semistableModularityLevel_of hGA1 hCoh hSBg) hilb (newVectorExistsExponentOne_holds (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) epsF (artEpsOf epsF (quotOf ramF) (aIndOf ramF hilb)
    (chrOf epsF ramF (quotOf ramF) (aIndOf ramF hilb))) ramF)
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainLevelNew (n : CasselmanNewVectorExists) : ModularityLevelEqConductor := (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainLevel_ofH hGA1 hCoh hSBg) hilb n
end TotallyRealModularity.EllipticConductor
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.CasselmanNewVector₂
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.Newvector.newV : EllipticConductor.CasselmanNewVectorExists := newVectorOfLocalNewVector_holds (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) EllipticConductor.epsF epsilonExponentArtinConductor_holds EllipticConductor.ramF localNewVector_holds
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.Newvector.mainLevel : ModularityLevelEqConductor := (FurtherClosedImplications.ModularityImplications.ConductorAndLevel.mainLevelNew hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.Newvector.newV hGA1)
end TotallyRealModularity.CasselmanNewVector₂
end
