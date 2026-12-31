import Functoriality.SmallRank.Assembly.ClosedImplications.Part02
import Functoriality.SmallRank.Assembly.ClosedImplications.Part04
import Functoriality.SmallRank.Assembly.ClosedImplications.Part05
import Functoriality.SmallRank.Assembly.ClosedImplications.Part06
import Functoriality.SmallRank.Assembly.ClosedImplications.Part07
import Functoriality.SmallRank.Assembly.ClosedImplications.Part11
import Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Functoriality.SmallRank.Assembly.ClosedImplications.Part16
import Functoriality.SmallRank.Assembly.ClosedImplications.Part17
import Functoriality.SmallRank.Assembly.ClosedImplications.Part18
import Functoriality.SmallRank.Assembly.ClosedImplications.Part19
import Functoriality.SmallRank.Assembly.ClosedImplications.Part20
import Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Functoriality.SmallRank.Assembly.ClosedImplications.Part29
import Functoriality.SmallRank.Assembly.ClosedImplications.Part31
import Functoriality.SmallRank.Assembly.ClosedImplications.Part32
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace MiddleDegreeVanishing
include hGA1 htwistedSpectral in
open _root_.ArithmeticGroupCohomology in
theorem _root_.FurtherClosedImplications.VanishingConsequences.midU3_of_van (hV : Van) : LocallySymmetricDeRham.MiddleDegreeUnitary3 :=
  LocallySymmetricDeRham.midU3_fin BaseChangeAndInduction.Main.glob (diesOverFiniteFieldOfVanishing_holds hV genNe) devChi levDesc baseChU_holds (FurtherClosedImplications.AuxiliaryImplications.chr_holds hGA1 htwistedSpectral) (LocallySymmetricDeRham.s6abs_of diesLift) steinF steinDv
    (strDies l4) (transpU locStr locComm actMk locGlob) topBd topSt geoU' shapiroLemma_holds topFin
end MiddleDegreeVanishing
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding SiegelStratumEmbedding₂ RunEx2 PGLCohomologyFinite PGLLevelDescent siegelStratumEmbedding_of_embedding parabolicLocalCoordinates_of_residueMap blocksU psiEx2 fsEx stablePlaceSetExists_holds lrgSplit runEx2_of shapeEx_of opsEx'_of subEx_of
  satAlg pglDescent_of_levelDescent degreeShiftingUniform_of
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.VanishingConsequences.VH.degreeShifting_unramified_of_vanishing (hV : Van) : LocalGlobalTorsion.DegreeShiftingUniformUnramified :=
  degreeShiftingUniformUnramified_of (MiddleDegreeVanishing.UnramifiedPieceExistence.pieceEx_of runEx2_unr ((FurtherClosedImplications.VanishingConsequences.midU3_of_van hGA1 htwistedSpectral) hV) localHeckeRingExists_holds lrgSplit resMap) levelCoefficientDescent_holds siegelSystemExists_holds finiteAndVanishingAboveDim_holds
    (chevalleySplitModuli_of_chebotarev (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) (psiEx2 resMap (nrmGl resMap) (tauEx resMap)) lamEx lrgSplit (fsEx resMap)
    (stablePlaceSetExists_of_global_norm (nrmGl resMap))
end VH
end MiddleDegreeVanishing
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocallySymmetricDeRham
include hGA1 in
theorem _root_.FurtherClosedImplications.AuxiliaryImplications.a2outP_of (h : ArchimedeanTorusAlgebraicCharacters) : A2outP := a2outPOf_holds ((FurtherClosedImplications.AuxiliaryImplications.inTwo_of hGA1) archCoch_holds)
  (eis3Of_holds calc_holds h ctF_holds GLTwoDatum.torusHeckeOnInvariantForms_holds GLTwoDatum.algH_holds cusp2_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2) harmonicStatementGL2_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.AuxiliaryImplications.classToCuspFormWithoutTemperedness_of (h : ArchimedeanTorusAlgebraicCharacters) : ClassToCuspFormWithoutTemperedness := classToCuspFormWithoutTemperedOfInputs_holds ((FurtherClosedImplications.AuxiliaryImplications.a2outP_of hGA1) h) UnitaryTraceFormula.galoisAlgebraicCharacter_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 UnitaryTraceFormula.localTraceProperties_holds
end LocallySymmetricDeRham
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocallySymmetricDeRham
include hGA1 in
theorem _root_.FurtherClosedImplications.AuxiliaryImplications.classToCuspFormWithoutTemperedness_holds : ClassToCuspFormWithoutTemperedness := (FurtherClosedImplications.AuxiliaryImplications.classToCuspFormWithoutTemperedness_of hGA1) archH_holds
end LocallySymmetricDeRham
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.hasseWeilConductorAwaySix_of_epsilonExponents (h1 : EpsilonExponentSemistable) (h2 : EpsilonExponentPotMultiplicative) (h3 : EpsilonExponentPotGood) : HasseWeilConductorAwaySix :=
  hasseWeilConductorAssembly_holds (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.epsA hGA1) (FurtherClosedImplications.ModularityImplications.locZ hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.locM hGA1 hCoh hSBg) cc gm goodModelTransport_holds RamanujanSelberg.tr RamanujanSelberg.mod (ModusPonensForm.ConditionalMainTheorem.parU hGA1) (ClosedImplications.FirstModularityImplications.modE hGA1) h1 h2 h3
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
noncomputable section
namespace TotallyRealModularity
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.epsilonExponentPotGood_of₂ (h : TateModuleLocalGlobalCompatibility) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (fa : TotallyRealFieldWithFrobeniusPower)
    (tg : EllipticTateModule.T.TateModuleGoodReduction) (br : EllipticTateModule.T.MinimalModelComparison) : EpsilonExponentPotGood :=
  (FurtherClosedImplications.ModularityImplications.ExponentAuxiliary.exp_of hGA1) h S mf C sm pu fa PadicAlgClValuationRing.tateModuleExistence_holds₂ tg br PotGoodIrreducibleCase.epsilonIrreducibleRankTwo_holds
end TotallyRealModularity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.epsilonExponentSemistable_holds : EpsilonExponentSemistable := epsilonExponentSemistable_of_tateModuleGoodReduction (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ RamanujanSelberg.unramifiedParameterRestriction_holds (ModusPonensForm.ConditionalMainTheorem.parU hGA1) totallyRealFieldWithFrobeniusPower_holds mulZ (FurtherClosedImplications.ClosedPatchingImplications.Top.stU hGA1 hSBg)
  MoretBaillyTheory.bigImageChebotarev_holds oddOrderPrimesChebotarev_holds EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.br
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.epsilonExponentPotMultiplicative_holds : EpsilonExponentPotMultiplicative := epsilonExponentPotMultiplicative_of (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ RamanujanSelberg.unramifiedParameterRestriction_holds (ModusPonensForm.ConditionalMainTheorem.parU hGA1) totallyRealFieldWithFrobeniusPower_holds (FurtherClosedImplications.ClosedPatchingImplications.Top.stU hGA1 hSBg)
  MoretBaillyTheory.bigImageChebotarev_holds oddOrderPrimesChebotarev_holds EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.br
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.epsilonExponentPotGood_holds : EpsilonExponentPotGood := (FurtherClosedImplications.ModularityImplications.epsilonExponentPotGood_of₂ hGA1) (FurtherClosedImplications.ModularityImplications.auxiliaryCompatibilityDatum hGA1 hCoh hSBg) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (ModusPonensForm.main_theorem_of_hypothesis hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ (ModusPonensForm.ConditionalMainTheorem.parU hGA1) totallyRealFieldWithFrobeniusPower_holds EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.br
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.hasseWeilConductorAwaySix_holds₂ : HasseWeilConductorAwaySix := (FurtherClosedImplications.ModularityImplications.hasseWeilConductorAwaySix_of_epsilonExponents hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.epsilonExponentSemistable_holds hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.epsilonExponentPotMultiplicative_holds hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.epsilonExponentPotGood_holds hGA1 hCoh hSBg)
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp UC Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction und fd)
open AutomorphyLifting.E (IsAttachedHalfExponent hp)
open AutomorphyLifting.E.HalfExponentBaseChange (sq tF isAttachedHalfExponent_iff baseChange_iff_isAttachedHalfExponent)
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.G
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.solWOf : SolWOf := fun gw ib AC C f T Tb _ _ _ F _ _ _ ι _ _ hh tF tB ss rep un irr m =>
  DescentFromCMFields.attached_descent_soluble gw (CyclicDescentNormLemmas.cyclicPrimeDegreeUnitaryDescent_of_traces ⟨AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of hCoh, (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)⟩ AC C f T Tb) ib ι hh tB irr m _ F rfl tF ss rep un
end TotallyRealModularity.G
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.G
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.residualPotentialAutomorphy_six : ResidualPotAutomorphyCyclotomicDegree 6 entriesInPrimeField := residual_potential_automorphy_cyclotomic_implication MoretBaillyTheory.twistedModularCurvePoint_holds (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) lgK intersectionSolubleTotallyReal_holds cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds (ClosedImplications.FirstModularityImplications.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob
end TotallyRealModularity.G
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.D
include hGA1 hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.D.residualPotentialAutomorphy_finiteField_cyclotomicIndex : G.ResidualPotAutomorphyCyclotomicDegree 24 G.cT := top2Of DworkFamily.G.fam₂ existsCoprimeModulusOfOrder_holds TotallyRealModularity.D.mon dworkFibreDeterminant_holds (curveTracelessFrobenius_implication MoretBaillyTheory.moretBaillyTotallyReal_holds dworkFibreDeterminant_holds) (wtOf DworkFamily.Z.stk)
  ((FurtherClosedImplications.ModularityImplications.D.seedOf hGA1) DworkFamily.Z.stk (ModusPonensForm.main_theorem_of_hypothesis hGA1) cc) (prime_switch_implication (FurtherClosedImplications.ModularityImplications.galGL hGA1 hSBg) (residual_automorphy_implication (ClosedImplications.FirstModularityImplications.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds) qCh BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂))
  (liftingStepReduction_holds (FurtherClosedImplications.ModularityImplications.lift1 hGA1 hSBg) ((FurtherClosedImplications.ModularityImplications.iwahoriLevelBaseChange_of hGA1) (ClosedImplications.AutomorphicImplications.tb0 hGA1)) splitAbsorbingFieldTower_holds RankTwoModularityLifting.uni) G.lgK G.intersectionSolubleTotallyReal_holds chebotarevDegreeOne_holds
end TotallyRealModularity.D
end
