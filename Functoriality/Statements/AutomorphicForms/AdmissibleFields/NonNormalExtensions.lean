import Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Functoriality.SmallRank.LFunctions.UnitaryConverseTheorem.Main
import Functoriality.SmallRank.LFunctions.UnitaryConverseTheorem.RankTwo
import Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.ParameterFamilies
import Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.SmallParameters
import Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.HeckeCharacterConstruction
import Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.TateMethod
import Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.TotallyComplexSums
import Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.ComplexPlaces
import Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.GlobalFunctionalEquation
import Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.LocalFactorInductivity
import Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.UnramifiedParameters
import Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.SupercuspidalTempered
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.PlaceComparison
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.Basic
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CliffordTheory
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.Globalization
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.InducedCharacters
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ExactCyclicLifts
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.FiniteQuotientAverages
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.DiagonalParts
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.InvariantPart
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.DimensionOnePowers
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.Restriction
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.SatakeClasses
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.DescentPigeonhole
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.PairsOfFields
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MixedArtin
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.NonNormalTensorProducts
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ExactTensorProducts
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.UnitaryNormalization
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TopFieldTensorProducts
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleClosureTensorProducts
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.DeepCharacterCandidates
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ConjugateSystems
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MackeyFormula
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.SolubleClosureModels
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TemperedEverywhere
import Functoriality.SmallRank.LFunctions.TateThesis.ComplexPrincipalSeries
theorem AdmissibleField.Cut.deep : SolubleTowers.N.DeepEx := SolubleTowers.N.deepEx SolubleTowers.xH SolubleTowers.art
theorem AdmissibleField.Cut.g1A : SolubleTowers.Cv.G1A := SolubleTowers.RankOneConverseTate.trans (SolubleTowers.RankOneConverseTate.tM SolubleTowers.RankOneConverseTate.totallyComplexSumsConverge_holds (SolubleTowers.RankOneConverseTate.fEn SolubleTowers.RankOneConverseTate.eul SolubleTowers.RankOneConverseTate.fourier_rapid_decay_of_test_function) SolubleTowers.RankOneConverseTate.fourier_rapid_decay_of_test_function)
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary)
namespace SolubleTowers.M
open SolubleTowers.N
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.ws : WsA := wsA (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.Z hGA1)
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.xw : ExactLiftsAreWeakLifts := exactLiftsAreWeakLifts_holds (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.Z hGA1)
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.spt : FamilySpansTotallyComplex := spanT (ClosedImplications.SO.M.I hGA1) art (ClosedImplications.SO.M.artin_auxiliary_of_hypothesis hGA1) xH globL
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.xv : VirtualRealizationExact := xV (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.Z hGA1) (AdmissibleField.Cut.SO.M.spt hGA1) (recSp (AdmissibleField.Cut.SO.M.Z hGA1))
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.xc : WeakCyclicLiftsExact₂ := xC (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.Z hGA1) (AdmissibleField.Cut.SO.M.spt hGA1) (recSp (AdmissibleField.Cut.SO.M.Z hGA1)) (ClosedImplications.SO.M.ac hGA1) twF (AdmissibleField.Cut.SO.M.ws hGA1)
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.xt : WeakTensorProductsExact := weak_tensor_products_exact (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.Z hGA1) (AdmissibleField.Cut.SO.M.spt hGA1) (recSp (AdmissibleField.Cut.SO.M.Z hGA1)) (ClosedImplications.SO.M.tpu hGA1)
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.allFieldsStatement_of_conv (hV : SolubleTowers.N.Conv) (hV1 : ConverseTheoremRankOne) : ExactLiftsAllDegrees :=
  qAll (allDescentProperties_of_hypotheses (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) (AdmissibleField.Cut.SO.M.xw hGA1) syA (AdmissibleField.Cut.SO.M.xc hGA1) (ClosedImplications.SO.M.ac hGA1) (ClosedImplications.SO.M.mA hGA1) twF) (gDiag (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) (AdmissibleField.Cut.SO.M.xw hGA1) syA invU (AdmissibleField.Cut.SO.M.xc hGA1) (AdmissibleField.Cut.SO.M.xt hGA1) (ClosedImplications.SO.M.ac hGA1) twF art) (allFlatSystemBase_of_hypotheses (AdmissibleField.Cut.SO.M.ws hGA1) syA art eig monI (ClosedImplications.SO.M.artin_auxiliary_of_hypothesis hGA1) (AdmissibleField.Cut.SO.M.xv hGA1))
    (gEx (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) syA art (ClosedImplications.SO.M.second_consequence_of_closed_hypothesis hGA1) twF AdmissibleField.Cut.deep cliffU cliffE invU (AdmissibleField.Cut.SO.M.xw hGA1) (AdmissibleField.Cut.SO.M.xc hGA1)) (gMul (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) syA art AdmissibleField.Cut.deep invU) (gP (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) syA)
    (g0' (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.Z hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) (AdmissibleField.Cut.SO.M.xw hGA1) syA (AdmissibleField.Cut.SO.M.xc hGA1) (ClosedImplications.SO.M.ac hGA1) art (ClosedImplications.SO.M.mA hGA1) twF eig mtE cmp kp (rtU extA) (AdmissibleField.Cut.SO.M.xv hGA1) AdmissibleField.Cut.deep invU) (gRes (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) (AdmissibleField.Cut.SO.M.xw hGA1) syA AdmissibleField.Cut.deep cliffU (AdmissibleField.Cut.SO.M.xc hGA1) art (ClosedImplications.SO.M.ac hGA1) (ClosedImplications.SO.M.mA hGA1) twF)
    (gA (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.Z hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) (AdmissibleField.Cut.SO.M.xw hGA1) syA (AdmissibleField.Cut.SO.M.xc hGA1) (ClosedImplications.SO.M.ac hGA1) (ClosedImplications.SO.M.auxiliary_statement_of_hypothesis hGA1) (infTc (ClosedImplications.SO.M.I hGA1) (TotallyRealFunctoriality.archimedean_input_of_extended_form (ClosedImplications.SO.M.hx hGA1)) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds) twF art ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms equalOrbitSums_holds hV hV1)
    (gCand (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) (AdmissibleField.Cut.SO.M.xw hGA1) syA AdmissibleField.Cut.deep cliffU (splitC (ClosedImplications.SO.M.I hGA1)) (ClosedImplications.SO.M.ac hGA1) twF art equalOrbitSums_holds) (gT (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) (ClosedImplications.SO.M.ac hGA1) twF art) (gPair (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) (AdmissibleField.Cut.SO.M.xw hGA1) syA (AdmissibleField.Cut.SO.M.xc hGA1) (ClosedImplications.SO.M.ac hGA1) art twF cmp) (AdmissibleField.Cut.SO.M.xt hGA1) twF cmp (AdmissibleField.Cut.SO.M.ws hGA1) syA
end SolubleTowers.M
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary)
namespace SolubleTowers.N
open SolubleTowers.M SolubleTowers.Cv UnitaryConverseTheorem.SolubleBaseChangeInduction
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.N.nonNormal_aux_statement : TpS := tpS fieldX tpInf (ClosedImplications.SO.M.infO hGA1) (ClosedImplications.SO.M.tU hGA1) (ClosedImplications.SO.M.tB hGA1) (ClosedImplications.SO.M.automorphic_induction_of_closed_hypothesis hGA1) (ClosedImplications.SO.M.bco hGA1) locEx (CMBaseChange.ramanujan_almost_all_rank_le_five (ClosedImplications.SO.M.O hGA1).core) (ClosedImplications.SO.M.t4f hGA1) (ClosedImplications.SO.M.t4i hGA1) (ClosedImplications.SO.M.I hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)
variable (W : WsA) (X : ExactLiftsAreWeakLifts) (Y : SyA) (D : DeepEx)
include hGA1 in
include W in
theorem _root_.AdmissibleField.Cut.SO.N.globalFunctionalEquationOfPair_holds₃ : GlobalFunctionalEquationOfPair := gFE localFactorInductivity_holds (ClosedImplications.SO.M.hx hGA1) (ClosedImplications.SO.M.I hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) W
include W X Y D
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.N.cvp : CvP := cvP (ClosedImplications.SO.M.I hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) Y D W X (ClosedImplications.SO.M.ac hGA1)
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.N.conv' : Conv :=
  conv (converseRankGeThree_of_functionalEquation (converseTheoremUnitary_of_simpleSupercuspidal SimpleTraceFormula.simpleSupercuspidal_types (ClosedImplications.SO.M.I hGA1)) ((AdmissibleField.Cut.SO.N.cvp hGA1) W X Y D) (cvD (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)) (AdmissibleField.Cut.SO.N.nonNormal_aux_statement hGA1) ((AdmissibleField.Cut.SO.N.globalFunctionalEquationOfPair_holds₃ hGA1) W) (monomialLocalFactor_holds (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)) (supportsToSystems_of_correspondence (ClosedImplications.SO.M.I hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) W) (ClosedImplications.SO.M.O hGA1).op4.ac
      SimpleTraceFormula.simpleSupercuspidal_types twF)
    (converseRankTwo_of_functionalEquation (ClosedImplications.SO.M.I hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) converseTheoremRankTwoUnitary_holds BaseChangeAndInduction.psc ((AdmissibleField.Cut.SO.N.cvp hGA1) W X Y D) (cvD (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)) ((AdmissibleField.Cut.SO.N.globalFunctionalEquationOfPair_holds₃ hGA1) W) (monomialLocalFactor_holds (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)) (supportsToSystems_of_correspondence (ClosedImplications.SO.M.I hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) W) xH W Y twF)
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.N.conv1A (A : G1A) : ConverseTheoremRankOne := converseRankOne_of_hypotheses (ClosedImplications.SO.M.I hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) A ((AdmissibleField.Cut.SO.N.cvp hGA1) W X Y D) ((AdmissibleField.Cut.SO.N.globalFunctionalEquationOfPair_holds₃ hGA1) W) W xH twF
end SolubleTowers.N
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary)
namespace SolubleTowers.M
open SolubleTowers.N
variable (A : SolubleTowers.Cv.G1A)
include A
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.qa : ExactLiftsAllDegrees := (AdmissibleField.Cut.SO.M.allFieldsStatement_of_conv hGA1) ((AdmissibleField.Cut.SO.N.conv' hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) (AdmissibleField.Cut.SO.M.xw hGA1) syA AdmissibleField.Cut.deep) ((AdmissibleField.Cut.SO.N.conv1A hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) (AdmissibleField.Cut.SO.M.xw hGA1) syA AdmissibleField.Cut.deep A)
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.ex : ExactTransferSolubleClosure := endX (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.Z hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) syA (wXa (ClosedImplications.SO.M.I hGA1)) qe cmp twF (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hGA1) ((AdmissibleField.Cut.SO.M.qa hGA1) A)
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.ew : WeakTransferSolubleClosure := endW (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.Z hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) syA (wXa (ClosedImplications.SO.M.I hGA1)) qe cmp twF (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hGA1) ((AdmissibleField.Cut.SO.M.qa hGA1) A) (ClosedImplications.SO.M.auxiliary_statement_of_hypothesis hGA1) (ClosedImplications.SO.M.bct hGA1) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.aa : StrongArtinAdmissible := strongArtinAdmissible_holds ((AdmissibleField.Cut.SO.M.ew hGA1) A) eig monI (ClosedImplications.SO.M.vg hGA1) (ClosedImplications.SO.M.mA hGA1) (ClosedImplications.SO.M.mB hGA1) (ClosedImplications.SO.M.v1 hGA1) art
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.nn : NonNormal := SolubleTowers.N.nonNormal automorphicTransferInputs_holds (ClosedImplications.SO.M.I hGA1) (modelsInAlgClosure_of_towers twF) (plD (ClosedImplications.SO.M.I hGA1)) twF ((AdmissibleField.Cut.SO.M.ew hGA1) A) ((AdmissibleField.Cut.SO.M.aa hGA1) A) (wXa (ClosedImplications.SO.M.I hGA1)) (wXt (ClosedImplications.SO.M.I hGA1)) (ClosedImplications.SO.M.tpall hGA1) (ClosedImplications.SO.M.infta hGA1) (ClosedImplications.SO.M.c4 hGA1) (ClosedImplications.SO.M.core hGA1) (ClosedImplications.SO.M.ab hGA1) (ClosedImplications.SO.M.inf00 hGA1)
end SolubleTowers.M
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary)
namespace SolubleTowers
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.nonNormal : NonNormal := (AdmissibleField.Cut.SO.M.nn hGA1) AdmissibleField.Cut.g1A
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.exactLifts : N.ExactTransferSolubleClosure := (AdmissibleField.Cut.SO.M.ex hGA1) AdmissibleField.Cut.g1A
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.weakLifts : N.WeakTransferSolubleClosure := (AdmissibleField.Cut.SO.M.ew hGA1) AdmissibleField.Cut.g1A
end SolubleTowers
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary)
namespace SolubleTowers
open M N
namespace M
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.second_assembled_auxiliary_statement : TPa := tPa (ClosedImplications.SO.M.I hGA1) (tPn (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.Z hGA1) (t3n (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.Z hGA1) (AdmissibleField.Cut.SO.M.spt hGA1) (recSp (AdmissibleField.Cut.SO.M.Z hGA1)) (ClosedImplications.SO.M.tpu hGA1)) (bCn (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) (AdmissibleField.Cut.SO.M.xw hGA1) (AdmissibleField.Cut.SO.exactLifts hGA1) (AdmissibleField.Cut.SO.weakLifts hGA1)) (baseChange_conjugate_members_finite_descents (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) (AdmissibleField.Cut.SO.M.xw hGA1) (AdmissibleField.Cut.SO.exactLifts hGA1) (AdmissibleField.Cut.SO.weakLifts hGA1))
  (deep_characters_unramified_at_places xH art) (ClosedImplications.SO.M.assembled_auxiliary_statement hGA1) (AdmissibleField.Cut.SO.exactLifts hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) syA (wXa (ClosedImplications.SO.M.I hGA1)) twF art) qe cmp twF (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hGA1) (ClosedImplications.SO.M.nonunitary_of_hypothesis hGA1)
end M
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.tensorAll' : TensorAll := tensorAll automorphicTransferInputs_holds (ClosedImplications.SO.M.I hGA1) (modelsInAlgClosure_of_towers twF) (plD (ClosedImplications.SO.M.I hGA1)) twF (AdmissibleField.Cut.SO.M.second_assembled_auxiliary_statement hGA1) (ClosedImplications.SO.M.tpall hGA1) (wXt (ClosedImplications.SO.M.I hGA1)) (ClosedImplications.SO.M.infta hGA1)
end SolubleTowers
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary)
namespace SolubleTowers
open M N
variable (S : OneVariableTwistSeparation)
include S
namespace M
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.mx : ExactTransferTotallyRealCompositum := mixX (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.Z hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) syA (wXa (ClosedImplications.SO.M.I hGA1)) qe cmp twF (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hGA1)
  (g86 (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) syA art cmp twF S (finiteDeepCandidates_holds (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) (AdmissibleField.Cut.SO.M.xw hGA1) syA cliffU (splitC (ClosedImplications.SO.M.I hGA1)) (ClosedImplications.SO.M.ac hGA1) twF art equalOrbitSums_holds (ClosedImplications.SO.M.mA hGA1) (AdmissibleField.Cut.SO.M.xc hGA1) (allDescentProperties_of_hypotheses (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) (AdmissibleField.Cut.SO.M.xw hGA1) syA (AdmissibleField.Cut.SO.M.xc hGA1) (ClosedImplications.SO.M.ac hGA1) (ClosedImplications.SO.M.mA hGA1) twF) ((AdmissibleField.Cut.SO.M.qa hGA1) AdmissibleField.Cut.g1A)) ((AdmissibleField.Cut.SO.M.qa hGA1) AdmissibleField.Cut.g1A) AdmissibleField.Cut.deep)
  (xCM (AdmissibleField.Cut.SO.M.ws hGA1) syA (ClosedImplications.SO.M.O hGA1).aiW (ClosedImplications.SO.M.O hGA1).bcW (ClosedImplications.SO.M.O hGA1).op4.op3.X2') (AdmissibleField.Cut.SO.exactLifts hGA1)
end M
namespace M
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.mw : WeakTransferTotallyRealCompositum := mixW (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.Z hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) syA qe cmp twF (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hGA1) (ClosedImplications.SO.M.auxiliary_statement_of_hypothesis hGA1) (infTc (ClosedImplications.SO.M.I hGA1) (TotallyRealFunctoriality.archimedean_input_of_extended_form (ClosedImplications.SO.M.hx hGA1)) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds ((AdmissibleField.Cut.SO.M.mx hGA1) S)
end M
end SolubleTowers
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary)
namespace SolubleTowers
open M N
namespace M
include hGA1 in
theorem _root_.AdmissibleField.Cut.SO.M.s1 : OneVariableTwistSeparation := sep1 (ClosedImplications.SO.M.I hGA1) (AdmissibleField.Cut.SO.M.Z hGA1) (AdmissibleField.Cut.SO.M.ws hGA1) syA art algebraicTwistSeparation_holds Sh.xG twF (AdmissibleField.Cut.SO.exactLifts hGA1) AdmissibleField.Cut.deep
end M
end SolubleTowers
end
