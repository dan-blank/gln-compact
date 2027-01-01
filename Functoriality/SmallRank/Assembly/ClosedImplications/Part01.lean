import Functoriality.SmallRank.Assembly.MainTheorems.ConditionalDeclarations
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Main
import Functoriality.SmallRank.LFunctions.DedekindConjecture.WhittakerBounds
import Functoriality.SmallRank.LFunctions.DedekindConjecture.MaximumModulus
import Functoriality.SmallRank.LFunctions.DedekindConjecture.ContinuationBounds
import Functoriality.SmallRank.LFunctions.DedekindConjecture.ProductHaarIntegral
import Functoriality.SmallRank.LFunctions.DedekindConjecture.Comparison
import Functoriality.SmallRank.LFunctions.DedekindConjecture.CharacterConvolution
import Functoriality.SmallRank.Assembly.SolubleTransfers.EulerFactorInduction
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.Main
import Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
import Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.Main
section
open Filter NumberField
set_option backward.isDefEq.respectTransparency false
namespace RamanujanSelberg
theorem _root_.ClosedImplications.LowRankResults.StrongMultiplicityOne₄.jac (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (k : CharactersWithLocalConditions.Fld) [NumberField k] (π : AutomorphicRepresentationsGL.UC k) (v : Pl k) (h : CasselmanExponentBound₂ (π.1.2.loc v)) :
    SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) := by
  obtain ⟨M, s, -⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.unitaryCuspSmallCentres_holds k (AutomorphicTensorProduct.cf π.1.2 π.2.1) v π.2.2
  exact ((ModusPonensForm.ConditionalTransfers.smfCoh hG (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)).2 k (AutomorphicTensorProduct.cf π.1.2 π.2.1) v π.2.2).2.1.1
    ⟨M, s, SegmentExponentVanishing.segment_exponent_zero_of_casselmanBound (x := WeilDeligneTheory.ptV k v) π.2.1 (LocalHarmonicAnalysis.locAll.1 k _ π.1.2 v).1.1 h (AutomorphicTensorProduct.cc_unit π.2.2 v) s⟩
end RamanujanSelberg
end
namespace CyclicBaseChange
namespace T
theorem _root_.ClosedImplications.AutomorphicImplications.T.op (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.Open := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG)
theorem _root_.ClosedImplications.AutomorphicImplications.T.reRes (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.ReRes := TotallyRealFunctoriality.real_place_restriction (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.mb ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms (ClosedImplications.AutomorphicImplications.T.op hG).aiW (ClosedImplications.AutomorphicImplications.T.op hG).op4.op3.reI'
theorem _root_.ClosedImplications.AutomorphicImplications.T.inf (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : InfinitesimalCharacterBaseChange₂ := infinitesimalCharacterBaseChange_holds (ClosedImplications.AutomorphicImplications.T.op hG).core.gl (ClosedImplications.AutomorphicImplications.T.reRes hG)
theorem _root_.ClosedImplications.AutomorphicImplications.T.one (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : One := oneOf BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ (ClosedImplications.AutomorphicImplications.T.op hG).aiW (ClosedImplications.AutomorphicImplications.T.op hG).bcW (adj (ClosedImplications.AutomorphicImplications.T.op hG).core.gl BaseChangeAndInduction.Main.poleX) (resInd (ClosedImplications.AutomorphicImplications.T.op hG).core.gl) totallyRealGaloisClosure_holds (bcF (ClosedImplications.AutomorphicImplications.T.op hG).core.gl) (ClosedImplications.AutomorphicImplications.T.inf hG)
end T
open T
end CyclicBaseChange
namespace SolubleTowers.M
open UnitaryConverseTheorem.SolubleBaseChangeInduction
theorem _root_.ClosedImplications.SO.M.O (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.Open := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG)
theorem _root_.ClosedImplications.SO.M.I (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicTensorProduct.In := (ClosedImplications.SO.M.O hG).core.gl
theorem _root_.ClosedImplications.SO.M.hx (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.MbX := ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general (ClosedImplications.SO.M.O hG).mb
theorem _root_.ClosedImplications.SO.M.hB (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ArchimedeanWhittakerTheory.R.BlockParameterFunctionalEquation := TotallyRealFunctoriality.archB_of (ClosedImplications.SO.M.O hG).ab
theorem _root_.ClosedImplications.SO.M.t4f (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TensorProductLocalParameters.T4f := CMBaseChange.t4F (ClosedImplications.SO.M.O hG).core (ClosedImplications.SO.M.O hG).tt2
theorem _root_.ClosedImplications.SO.M.t4i (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TensorProductLocalParameters.T4i := (ClosedImplications.SO.M.O hG).op4.op1.t4i
theorem _root_.ClosedImplications.SO.M.infO (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : WeakBaseChangeInfinitesimalCharacter := inf' (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.hx hG) (ClosedImplications.SO.M.hB hG) (ClosedImplications.SO.M.O hG).op4.ac
theorem _root_.ClosedImplications.SO.M.tU (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperedCyclicDescent := temperedCyclicDescent_of_temperedIffHalfIntegral (up' (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.hx hG) (ClosedImplications.SO.M.hB hG) (ClosedImplications.SO.M.O hG).op4.ac) (ClosedImplications.SO.M.infO hG) tpInf
theorem _root_.ClosedImplications.SO.M.tB (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperedFromInduction := temperedFromInduction_of_halfIntegral (CMBaseChange.ramanujan_almost_all_rank_le_five (ClosedImplications.SO.M.O hG).core) (ClosedImplications.SO.M.t4i hG) tpInf
theorem _root_.ClosedImplications.SO.M.automorphic_induction_of_closed_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AIo := ai' (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.hx hG) (ClosedImplications.SO.M.hB hG) (ClosedImplications.SO.M.O hG).op4.ac
theorem _root_.ClosedImplications.SO.M.bco (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BaseChangeOfAutomorphicInduction := bc' (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.hx hG) (ClosedImplications.SO.M.hB hG) (ClosedImplications.SO.M.O hG).op4.ac
theorem _root_.ClosedImplications.SO.M.core (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Core := core' (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.hx hG) (ClosedImplications.SO.M.hB hG) (ClosedImplications.SO.M.O hG).op4.ac (AutomorphicTensorProduct.finalT1 (ClosedImplications.SO.M.O hG).core) (CMBaseChange.ramanujan_almost_all_rank_le_five (ClosedImplications.SO.M.O hG).core) (ClosedImplications.SO.M.t4f hG) (ClosedImplications.SO.M.t4i hG)
theorem _root_.ClosedImplications.SO.M.arthur_clozel_induction_baseChange (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ComplexCyclicInductionAndBaseChange := aCo (temperedOverAdmissible_of_descent_of_induction fieldX tpInf (ClosedImplications.SO.M.infO hG) (ClosedImplications.SO.M.tU hG) (ClosedImplications.SO.M.tB hG) (ClosedImplications.SO.M.automorphic_induction_of_closed_hypothesis hG) (ClosedImplications.SO.M.bco hG) locEx) (ClosedImplications.SO.M.automorphic_induction_of_closed_hypothesis hG) (ClosedImplications.SO.M.bco hG) twF
theorem _root_.ClosedImplications.SO.M.ac (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : CyclicInductionAndBaseChange := aC (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hG) qe cmp twF
theorem _root_.ClosedImplications.SO.M.tpall (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperedAtSphericalPlaces₂ := tpAll fieldX tpInf (ClosedImplications.SO.M.infO hG) (ClosedImplications.SO.M.tU hG) (ClosedImplications.SO.M.tB hG) (ClosedImplications.SO.M.automorphic_induction_of_closed_hypothesis hG) (ClosedImplications.SO.M.bco hG) locEx (ClosedImplications.SO.M.t4f hG) (ClosedImplications.SO.M.t4i hG) (ClosedImplications.SO.M.I hG) twF
theorem _root_.ClosedImplications.SO.M.nonunitary_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NonUnitaryIsobaricCyclicTransfer := nonunitary_sums_cyclic_lifts (ClosedImplications.SO.M.I hG) (wXa (ClosedImplications.SO.M.I hG)) (wXb (ClosedImplications.SO.M.I hG))
theorem _root_.ClosedImplications.SO.M.auxiliary_statement_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : CyclicTransferInfinitesimalCharacters := infA (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.infO hG) (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hG) qe cmp twF
theorem _root_.ClosedImplications.SO.M.infta (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : InfCharTensorAdmissible := infTa (ClosedImplications.SO.M.I hG) (infTc (ClosedImplications.SO.M.I hG) (TotallyRealFunctoriality.archimedean_input_of_extended_form (ClosedImplications.SO.M.hx hG)) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds) (ClosedImplications.SO.M.infO hG) (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hG) qe cmp twF
theorem _root_.ClosedImplications.SO.M.bct (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BCt := bCt (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.nonunitary_of_hypothesis hG) (ClosedImplications.SO.M.ac hG) (ClosedImplications.SO.M.auxiliary_statement_of_hypothesis hG) twF
theorem _root_.ClosedImplications.SO.M.assembled_auxiliary_statement (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TPc := tPc (ClosedImplications.SO.M.I hG) (ModusPonensForm.LL.LocalLanglandsConsequences.tensor hG).2 (step1 (ClosedImplications.SO.M.I hG) algebraicTwistSeparation_holds (mark xH Sh.xG art twF cmp) (splitC (ClosedImplications.SO.M.I hG)) (ClosedImplications.SO.M.ac hG) (ClosedImplications.SO.M.nonunitary_of_hypothesis hG))
  (aux2 xH Sh.xG art twF cmp) (ClosedImplications.SO.M.bct hG) cmp twF (splitSMO (ClosedImplications.SO.M.I hG))
theorem _root_.ClosedImplications.SO.M.tpt (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TensorProductsOverTowers := tPt (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.assembled_auxiliary_statement hG) qe cmp twF (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hG) (ClosedImplications.SO.M.nonunitary_of_hypothesis hG)
theorem _root_.ClosedImplications.SO.M.tpu (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TPu := tPu (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.assembled_auxiliary_statement hG) (ClosedImplications.SO.M.tpt hG)
theorem _root_.ClosedImplications.SO.M.c4 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : C4g := c4g (ClosedImplications.SO.M.I hG) (wXt (ClosedImplications.SO.M.I hG))
end SolubleTowers.M
namespace SolubleTowers.M
theorem _root_.ClosedImplications.SO.M.mA (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : MtA := Sh.mtA (ClosedImplications.SO.M.I hG)
theorem _root_.ClosedImplications.SO.M.mB (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : MtB := Sh.mtB (ClosedImplications.SO.M.I hG)
theorem _root_.ClosedImplications.SO.M.v1 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : VirtualIrreducibleCuspidal := Sh.virtualIrreducibleCuspidal_holds (ClosedImplications.SO.M.I hG)
theorem _root_.ClosedImplications.SO.M.xU (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ExU := Sh.exU (ClosedImplications.SO.M.I hG) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
theorem _root_.ClosedImplications.SO.M.vg (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : VAg := vAg (ClosedImplications.SO.M.mA hG)
theorem _root_.ClosedImplications.SO.M.rf (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Ref := ref (ClosedImplications.SO.M.I hG) monI (ClosedImplications.SO.M.xU hG) (wXb (ClosedImplications.SO.M.I hG)) art mtE
theorem _root_.ClosedImplications.SO.M.second_consequence_of_closed_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AxB := axB Sh.xG eig (ClosedImplications.SO.M.mA hG)
theorem _root_.ClosedImplications.SO.M.third_consequence_of_closed_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AxI := axI monI (ClosedImplications.SO.M.ac hG) (ClosedImplications.SO.M.mA hG) (ClosedImplications.SO.M.mB hG) (ClosedImplications.SO.M.v1 hG) (ClosedImplications.SO.M.vg hG) twF
theorem _root_.ClosedImplications.SO.M.upp (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Up := up (ClosedImplications.SO.M.I hG) twF cmp (ClosedImplications.SO.M.bct hG) (ClosedImplications.SO.M.ac hG) (ClosedImplications.SO.M.mA hG) (ClosedImplications.SO.M.mB hG) (ClosedImplications.SO.M.v1 hG) (ClosedImplications.SO.M.vg hG) monI
theorem _root_.ClosedImplications.SO.M.inductive_statement_forall_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : SolubleStepInductionAllDegrees := pAll (ClosedImplications.SO.M.second_consequence_of_closed_hypothesis hG) (ClosedImplications.SO.M.third_consequence_of_closed_hypothesis hG) (axE (ClosedImplications.SO.M.I hG) monI (ClosedImplications.SO.M.ac hG) (ClosedImplications.SO.M.mA hG) eig twF art (ClosedImplications.SO.M.rf hG) (ClosedImplications.SO.M.third_consequence_of_closed_hypothesis hG)) (axP monI (ClosedImplications.SO.M.xU hG) (wXb (ClosedImplications.SO.M.I hG)) mtE)
  (axT (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.mA hG) (ClosedImplications.SO.M.ac hG) twF (ClosedImplications.SO.M.tpu hG) (wXb (ClosedImplications.SO.M.I hG)) (wXt (ClosedImplications.SO.M.I hG)) (ClosedImplications.SO.M.xU hG) eig monI equalOrbitSums_holds mtE (ClosedImplications.SO.M.rf hG) (ClosedImplications.SO.M.second_consequence_of_closed_hypothesis hG)) (l6 eig) (l7 eig) (l8 eig) (l9 eig) (m9 (ClosedImplications.SO.M.rf hG) mtE monI)
  (m10 (ClosedImplications.SO.M.rf hG) mtE monI kp (ClosedImplications.SO.M.upp hG)) (m11 Sh.rtG eig monI (ClosedImplications.SO.M.xU hG) kp (ClosedImplications.SO.M.upp hG) mtE twF (ClosedImplications.SO.M.rf hG)) (m12 eig (ClosedImplications.SO.M.tpu hG) (ClosedImplications.SO.M.mA hG) monI (ClosedImplications.SO.M.vg hG) mtE) (m4 mono (ClosedImplications.SO.M.vg hG) (ClosedImplications.SO.M.v1 hG) art (ClosedImplications.SO.M.mA hG)) twF
theorem _root_.ClosedImplications.SO.M.artin_auxiliary_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : StrongArtinTotallyComplex := strongArtinTotallyComplex_of (ClosedImplications.SO.M.inductive_statement_forall_of_hypothesis hG) (ClosedImplications.SO.M.vg hG) (ClosedImplications.SO.M.mA hG)
theorem _root_.ClosedImplications.SO.M.artin_statement_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : StrongArtinTower := strongArtinTower_of (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.artin_auxiliary_of_hypothesis hG) qe (ClosedImplications.SO.M.ac hG) (ClosedImplications.SO.M.nonunitary_of_hypothesis hG) cmp twF (ClosedImplications.SO.M.mA hG) (ClosedImplications.SO.M.mB hG) (ClosedImplications.SO.M.xU hG) mtE eig art (ClosedImplications.SO.M.vg hG)
theorem _root_.ClosedImplications.SO.M.strongArtinTotallyReal_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : StrongArtinSolubleTotallyReal := strongArtinTotallyReal_of_weakInduction (ClosedImplications.SO.M.artin_statement_of_hypothesis hG) (brQ eig monI (ClosedImplications.SO.M.vg hG)) (ClosedImplications.SO.M.O hG).aiW (ClosedImplications.SO.M.mB hG) (ClosedImplications.SO.M.vg hG) (ClosedImplications.SO.M.v1 hG)
theorem _root_.ClosedImplications.SO.M.inf00 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ArtinInfinityTypeOfMatching := infinitesimalChar_zero_of_baseChange (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.bct hG) twF (ClosedImplications.SO.M.mA hG) (ClosedImplications.SO.M.mB hG) (ClosedImplications.SO.M.O hG).bcW (TotallyRealFunctoriality.real_place_restriction (ClosedImplications.SO.M.hx hG) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms (ClosedImplications.SO.M.O hG).aiW (ClosedImplications.SO.M.O hG).op4.op3.reI')
end SolubleTowers.M
namespace SolubleTowers
open M
theorem _root_.ClosedImplications.SO.M.ab (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ContragredientTransport := contragredientTransport_of_hypotheses automorphicTransferInputs_holds (ClosedImplications.SO.M.xU hG) (lFac (ClosedImplications.SO.M.I hG) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)) (ClosedImplications.SO.M.mA hG) mtE (ModusPonensForm.ArtinDedekindSatoTate.intL hG) ArtinSatoTate.frobeniusContragredientCompat₂ (ArtinSatoTate.nonTriv ArtinSatoTate.openKer (ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds)) ArtinSatoTate.openKer
  ArtinSatoTate.roots ArtinSatoTate.hol (ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds)
theorem _root_.ClosedImplications.SO.towers (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Towers := fun F K _ _ _ _ _ _ h =>
  ⟨e3 (ClosedImplications.SO.M.I hG) automorphicTransferInputs_holds (modelsInAlgClosure_of_towers twF) (plD (ClosedImplications.SO.M.I hG)) twF (ClosedImplications.SO.M.tpt hG) (ClosedImplications.SO.M.tpall hG) (wXt (ClosedImplications.SO.M.I hG)) (ClosedImplications.SO.M.infta hG) F K h, e4 (ClosedImplications.SO.M.I hG) automorphicTransferInputs_holds (modelsInAlgClosure_of_towers twF) (plD (ClosedImplications.SO.M.I hG)) twF (ClosedImplications.SO.M.tpu hG) (ClosedImplications.SO.M.c4 hG) (ClosedImplications.SO.M.core hG) (ClosedImplications.SO.M.infta hG) F K h,
    e5 (ClosedImplications.SO.M.ab hG) (modelsInAlgClosure_of_towers twF) (ClosedImplications.SO.M.artin_statement_of_hypothesis hG) (ClosedImplications.SO.M.v1 hG) (ClosedImplications.SO.M.vg hG) (ClosedImplications.SO.M.inf00 hG) twF F K h⟩
theorem _root_.ClosedImplications.SO.radical' (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Radical := radical (ClosedImplications.SO.M.ab hG) (modelsInAlgClosure_of_towers twF) (ClosedImplications.SO.M.strongArtinTotallyReal_of_hypothesis hG) (ClosedImplications.SO.M.inf00 hG)
end SolubleTowers
namespace SolubleTowers
open M
theorem _root_.ClosedImplications.SO.baseChange (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BaseChange := fun K K' _ _ _ _ _ a =>
  ⟨e1 automorphicTransferInputs_holds (ClosedImplications.SO.M.I hG) (modelsInAlgClosure_of_towers twF) (plD (ClosedImplications.SO.M.I hG)) (aIt (ClosedImplications.SO.M.ac hG) (ClosedImplications.SO.M.auxiliary_statement_of_hypothesis hG) twF) (wXa (ClosedImplications.SO.M.I hG)) (ClosedImplications.SO.M.bct hG) K K' a, fun g p =>
    ⟨e2 automorphicTransferInputs_holds (ClosedImplications.SO.M.I hG) (modelsInAlgClosure_of_towers twF) (plD (ClosedImplications.SO.M.I hG)) (ClosedImplications.SO.M.ac hG) K K' a g p, fib automorphicTransferInputs_holds (ClosedImplications.SO.M.I hG) (modelsInAlgClosure_of_towers twF) (plD (ClosedImplications.SO.M.I hG)) (ClosedImplications.SO.M.ac hG) K K' a g p⟩⟩
end SolubleTowers
namespace SolubleTowers
theorem _root_.ClosedImplications.SO.artinIn (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ArtinInside := artinInside (noInvR (ClosedImplications.SO.radical' hG)) indL
theorem _root_.ClosedImplications.SO.dedekindIn (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : DedekindInside := dedekindInside (noInvR (ClosedImplications.SO.radical' hG)) indL
theorem _root_.ClosedImplications.SO.main (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BaseChange ∧ Towers ∧ Radical ∧ ArtinInside ∧ DedekindInside := ⟨(ClosedImplications.SO.baseChange hG), (ClosedImplications.SO.towers hG), (ClosedImplications.SO.radical' hG), (ClosedImplications.SO.artinIn hG), (ClosedImplications.SO.dedekindIn hG)⟩
end SolubleTowers
section
open NumberField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
theorem _root_.ClosedImplications.AutomorphicImplications.jacT (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : JacquetCasselmanTemperednessCriterion := fun k _ π v h => by
  have t := (ClosedImplications.LowRankResults.StrongMultiplicityOne₄.jac hG) k π v (CasselmanCriterion.jb (LocalHarmonicAnalysis.locAll.1 k _ π.1.2 v).1.1 h)
  exact ⟨t, CasselmanCriterion.half t⟩
theorem _root_.ClosedImplications.AutomorphicImplications.jacS (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : StrictJacquetExponentCongruence := fun k _ π v h => by
  obtain ⟨M, s, -⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.unitaryCuspSmallCentres_holds k (AutomorphicTensorProduct.cf π.1.2 π.2.1) v π.2.2
  have c1 := CasselmanCriterion.card (x := WeilDeligneTheory.ptV k v) π.2.1 (LocalHarmonicAnalysis.locAll.1 k _ π.1.2 v).1.1 h (AutomorphicTensorProduct.cc_unit π.2.2 v) s
  obtain ⟨r, b, c, e, eM, hX⟩ := TotallyRealFunctoriality.exists_segments_reciprocity_eq_sum (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG) s (π.1.2.loc v) rfl
  have hpar : π.1.2.par (WeilDeligneTheory.ptV k v) = ∑ i, ({b i} : WeilDeligneTheory.Par (WeilDeligneTheory.ptV k v)) := e
  have r1 : r ≤ 1 := by simpa [eM] using c1
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨a, ha, j, -, rfl⟩ := TotallyRealFunctoriality.mem_sup.1 hp
  obtain ⟨d, hd, j', -, rfl⟩ := TotallyRealFunctoriality.mem_sup.1 hq
  obtain ⟨i, rfl⟩ := AutomorphicComparison.mem_sum_sing.1 (hpar ▸ ha)
  obtain ⟨i', rfl⟩ := AutomorphicComparison.mem_sum_sing.1 (hpar ▸ hd)
  obtain rfl : i = i' := Fin.ext (by have := i.2; have := i'.2; omega)
  exact ⟨(j' : ℤ) - j, by push_cast; ring⟩
end CyclicBaseChange
end
end
section
open NumberField Filter
namespace CyclicBaseChange
open TotallyRealFunctoriality (ofUnitaryCusp)
namespace Top
theorem _root_.ClosedImplications.AutomorphicImplications.Top.o3 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.FunctorialityHypotheses := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG).op4.op3
theorem _root_.ClosedImplications.AutomorphicImplications.Top.o2 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.FunctorialityClauseHypotheses := (ClosedImplications.AutomorphicImplications.Top.o3 hG).op2
theorem _root_.ClosedImplications.AutomorphicImplications.Top.inn (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicTensorProduct.In := (ClosedImplications.AutomorphicImplications.Top.o2 hG).core.gl
theorem _root_.ClosedImplications.AutomorphicImplications.Top.hy (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.TemperednessDescent.Hy := ⟨(ClosedImplications.AutomorphicImplications.Top.inn hG), (ClosedImplications.AutomorphicImplications.Top.o2 hG).sch, TotallyRealFunctoriality.v4, (ClosedImplications.AutomorphicImplications.Top.o2 hG).toOp1.bcN, (ClosedImplications.AutomorphicImplications.Top.o2 hG).smF, TotallyRealFunctoriality.inf4 (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.o2 hG).mb, CMBaseChange.t4F (ClosedImplications.AutomorphicImplications.Top.o2 hG).core (ClosedImplications.AutomorphicImplications.Top.o2 hG).tt2, (ClosedImplications.AutomorphicImplications.Top.o2 hG).t4i, RankinSelbergTheory.Main.ms⟩
theorem _root_.ClosedImplications.AutomorphicImplications.Top.sh0 (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ExtremalShiftBound := CyclicBaseChange.sh0 (ClosedImplications.AutomorphicImplications.Top.inn hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.sym (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Sym := CyclicBaseChange.symS (ClosedImplications.AutomorphicImplications.Top.inn hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.sh (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Sh := CyclicBaseChange.sh (ClosedImplications.AutomorphicImplications.Top.sh0 hG) (ClosedImplications.AutomorphicImplications.Top.sym hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.delT (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ExponentBelowHalfExists := CyclicBaseChange.delT (ClosedImplications.AutomorphicImplications.Top.inn hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.pow (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Pow := CyclicBaseChange.pow (ClosedImplications.AutomorphicImplications.Top.inn hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.tGx (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TGx := CyclicBaseChange.tGx (ModusPonensForm.LL.LocalLanglandsConsequences.tensor hG).1 (ModusPonensForm.LL.LocalLanglandsConsequences.tensor hG).2
theorem _root_.ClosedImplications.AutomorphicImplications.Top.invF (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : FiniteExponentInvariance := CyclicBaseChange.invF (ClosedImplications.AutomorphicImplications.Top.o2 hG).sch (ClosedImplications.AutomorphicImplications.Top.o2 hG).t3F
theorem _root_.ClosedImplications.AutomorphicImplications.Top.invI (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : InfiniteExponentInvariance := CyclicBaseChange.invI (ClosedImplications.AutomorphicImplications.Top.inn hG) (CMBaseChange.ArchimedeanSeparation.aux_statement_of_cm_statement (ClosedImplications.AutomorphicImplications.Top.o2 hG).mb)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.cls (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Cls := CyclicBaseChange.cls (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.sym hG) (ClosedImplications.AutomorphicImplications.Top.sh hG) (ClosedImplications.AutomorphicImplications.Top.delT hG) (ClosedImplications.AutomorphicImplications.Top.pow hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.t4S (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : T4S := CyclicBaseChange.t4S (ClosedImplications.AutomorphicImplications.Top.hy hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.bdDn (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BdDn := CyclicBaseChange.bdDn (ClosedImplications.AutomorphicImplications.Top.hy hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.pInf (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperedOfCongruentAtInfinity := CyclicBaseChange.pInf (ClosedImplications.AutomorphicImplications.Top.hy hG) (ClosedImplications.AutomorphicImplications.Top.tGx hG) (ClosedImplications.AutomorphicImplications.Top.cls hG) (ClosedImplications.AutomorphicImplications.Top.invF hG) (ClosedImplications.AutomorphicImplications.Top.invI hG) (ClosedImplications.AutomorphicImplications.Top.t4S hG) (ClosedImplications.AutomorphicImplications.Top.bdDn hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.pFin (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperedOfCongruentAtFinitePlace := CyclicBaseChange.pFin (ClosedImplications.AutomorphicImplications.Top.hy hG) (ClosedImplications.AutomorphicImplications.Top.tGx hG) (ClosedImplications.AutomorphicImplications.Top.cls hG) (ClosedImplications.AutomorphicImplications.Top.invF hG) (ClosedImplications.AutomorphicImplications.Top.invI hG) (ClosedImplications.AutomorphicImplications.Top.t4S hG) (ClosedImplications.AutomorphicImplications.Top.bdDn hG)
end Top
end CyclicBaseChange
end
namespace CyclicBaseChange
namespace Top
theorem _root_.ClosedImplications.AutomorphicImplications.Top.nonunitaryTensorDominance_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NonunitaryTensorAtSplitPrincipalSeries := CyclicBaseChange.nonunitaryTensorDominance_of_tensorDominance (ClosedImplications.AutomorphicImplications.Top.o2 hG).core (CMBaseChange.w2I (ClosedImplications.AutomorphicImplications.Top.o2 hG).core (ClosedImplications.AutomorphicImplications.Top.o2 hG).tt2)
  (tensorProductWithDominance_holds (ClosedImplications.AutomorphicImplications.Top.inn hG) CMBaseChange.comb (CMBaseChange.ex2 (ClosedImplications.AutomorphicImplications.Top.inn hG)) (CMBaseChange.local_LFactor_poles (ClosedImplications.AutomorphicImplications.Top.inn hG)) (converse_with_dominance_of_localDominance locDom))
theorem _root_.ClosedImplications.AutomorphicImplications.Top.exponentDictionary_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ExponentDictionary := CyclicBaseChange.exponentDictionary_of_supercuspidal (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.o2 hG).sch
end Top
end CyclicBaseChange
namespace CyclicBaseChange
open A
theorem _root_.ClosedImplications.AutomorphicImplications.A.op (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.Open := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG)
end CyclicBaseChange
section
open NumberField
namespace CyclicBaseChange
open SolvableCase
namespace SolvableCase
theorem _root_.ClosedImplications.AutomorphicImplications.SolvableCase.O (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.Open := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG)
theorem _root_.ClosedImplications.AutomorphicImplications.SolvableCase.I (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicTensorProduct.In := (ClosedImplications.AutomorphicImplications.SolvableCase.O hG).core.gl
theorem _root_.ClosedImplications.AutomorphicImplications.SolvableCase.hx (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.MbX := ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general (ClosedImplications.AutomorphicImplications.SolvableCase.O hG).mb
theorem _root_.ClosedImplications.AutomorphicImplications.SolvableCase.hB (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ArchimedeanWhittakerTheory.R.BlockParameterFunctionalEquation := TotallyRealFunctoriality.archB_of (ClosedImplications.AutomorphicImplications.SolvableCase.O hG).ab
theorem _root_.ClosedImplications.AutomorphicImplications.SolvableCase.hC (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete := (ClosedImplications.AutomorphicImplications.SolvableCase.O hG).op4.ac
end SolvableCase
end CyclicBaseChange
end
namespace CyclicBaseChange
namespace Top
theorem _root_.ClosedImplications.AutomorphicImplications.Top.mb (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TensorProductLocalParameters.StrongMultiplicityOnePair := CMBaseChange.ArchimedeanSeparation.aux_statement_of_cm_statement (ClosedImplications.AutomorphicImplications.Top.o2 hG).mb
theorem _root_.ClosedImplications.AutomorphicImplications.Top.tauT (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TwistsTempered := CyclicBaseChange.twist_tempered_of_infinite_places (ClosedImplications.AutomorphicImplications.Top.pInf hG)
theorem _root_.ClosedImplications.AutomorphicImplications.Top.nonvanishingUnramifiedCM_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NonvanishingUnramifiedCM := nonvanishingUnramifiedCM_of_order (nonvanishingUnramifiedCMOrder_of_lift entire_on_every_line (tLift3 (ClosedImplications.AutomorphicImplications.Top.pInf hG) (ClosedImplications.AutomorphicImplications.Top.o2 hG).sch (ClosedImplications.AutomorphicImplications.Top.o2 hG).smF)) (genD (ClosedImplications.AutomorphicImplications.Top.inn hG))
theorem _root_.ClosedImplications.AutomorphicImplications.Top.nVX (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NonvanishingEvenCM := CyclicBaseChange.nVX (ClosedImplications.AutomorphicImplications.Top.inn hG) AutomorphicTensorProduct.fl (ClosedImplications.AutomorphicImplications.Top.nonvanishingUnramifiedCM_of hG) (chiT (SolubleTowers.extC SolubleTowers.extA))
theorem _root_.ClosedImplications.AutomorphicImplications.Top.sumI (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ComplexExponentsAdd := CyclicBaseChange.complexExponentsAdd_of_split (ClosedImplications.AutomorphicImplications.Top.o2 hG).core ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds (complexExponentsAddSplit_holds (ClosedImplications.AutomorphicImplications.Top.o2 hG).core (ClosedImplications.AutomorphicImplications.Top.sym hG) (ClosedImplications.AutomorphicImplications.Top.sh hG) (ClosedImplications.AutomorphicImplications.Top.delT hG)
  (zeroX2 (ClosedImplications.AutomorphicImplications.Top.o2 hG).core (ArchimedeanWhittakerTheory.weakTensorInfinitesimalCharacter_holds (ClosedImplications.AutomorphicImplications.Top.inn hG)) RankinSelbergTheory.PoleAnalysis.poleG2 (ClosedImplications.AutomorphicImplications.Top.mb hG) (ClosedImplications.AutomorphicImplications.Top.tauT hG) (ClosedImplications.AutomorphicImplications.Top.o2 hG).sch (ClosedImplications.AutomorphicImplications.Top.o2 hG).t3F (ClosedImplications.AutomorphicImplications.Top.o2 hG).smF) (zeroMirrorImage_of_inputs (ClosedImplications.AutomorphicImplications.Top.inn hG) (ClosedImplications.AutomorphicImplications.Top.mb hG) (ClosedImplications.AutomorphicImplications.Top.tauT hG) (ClosedImplications.AutomorphicImplications.Top.o2 hG).smF (ClosedImplications.AutomorphicImplications.Top.o2 hG).sch) (ClosedImplications.AutomorphicImplications.Top.nVX hG))
theorem _root_.ClosedImplications.AutomorphicImplications.Top.topI (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : InfinitePlaceExponentBound := CyclicBaseChange.topI (ClosedImplications.AutomorphicImplications.Top.inn hG) (AutomorphicTensorProduct.finalT1 (ClosedImplications.AutomorphicImplications.Top.o2 hG).core) (ClosedImplications.AutomorphicImplications.Top.sh hG) (ClosedImplications.AutomorphicImplications.Top.sumI hG)
end Top
end CyclicBaseChange
section
open NumberField
theorem _root_.ClosedImplications.AutomorphicImplications.t4A (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K], SolubleTowers.Adm K → ∀ π : AutomorphicRepresentationsGL.UC K, CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π :=
  fun K _ ad π ae => CyclicBaseChange.TemperedWeakLiftSoluble.sol (ClosedImplications.SO.M.O hG).op4.op3.supercuspidalCorrespondenceExists_holds (TotallyRealFunctoriality.smf (ClosedImplications.SO.M.I hG)) UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf π
    (CyclicBaseChange.TemperedWeakLiftSoluble.core (ClosedImplications.SO.M.I hG) UnitaryConverseTheorem.SolubleBaseChangeInduction.fieldX UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf (ClosedImplications.SO.M.infO hG) (ClosedImplications.SO.M.tU hG) (ClosedImplications.SO.M.tB hG) (ClosedImplications.SO.M.automorphic_induction_of_closed_hypothesis hG) (ClosedImplications.SO.M.bco hG) UnitaryConverseTheorem.SolubleBaseChangeInduction.locEx
      (ClosedImplications.SO.M.t4f hG) (ClosedImplications.SO.M.t4i hG) K ad (TotallyRealFunctoriality.ofUnitaryCusp π) π.2.2 ae)
end
section
open NumberField Filter
namespace CyclicBaseChange
namespace SymSquareTwistedExteriorOrders
open A A.AsaiPoleEmbedding
theorem _root_.ClosedImplications.AutomorphicImplications.SymSquareTwistedExteriorOrders.asF (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TwistedAsaiOrdersAnyBase :=
  twistedAsaiOrdersAnyBase_of (ClosedImplications.AutomorphicImplications.Top.inn hG) (asaiPoleAnyBase_of_flicker_distinction embAll (globP dominatedFamilyContinuation_holds) (dist hkE)) (unramifiedHeckeExtensionAnyBase_of embAll (SolubleTowers.extC SolubleTowers.extA)) (splitStrongMultiplicityOneAnyBase_of (SolubleTowers.splitC (ClosedImplications.AutomorphicImplications.Top.inn hG)))
end SymSquareTwistedExteriorOrders
open SymSquareTwistedExteriorOrders in
theorem _root_.ClosedImplications.AutomorphicImplications.temperedAERankSixSeven_of (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TemperedAERankLeSixOrSevenWithCharacter := fun K _ ad π H => (ClosedImplications.AutomorphicImplications.t4A hG) K ad π (tempered_almost_everywhere (ClosedImplications.AutomorphicImplications.Top.inn hG) A.dual_cusp_form_properties RamanujanGL6.c6 RamanujanGL6.c7
  (up (ClosedImplications.AutomorphicImplications.Top.inn hG) SolubleTowers.twF (ClosedImplications.SO.M.bct hG) (ClosedImplications.SO.M.tpt hG) (fun _ _ _ a t => unitaryPairLiesInSystem_of_symExtSquareOrders (ClosedImplications.AutomorphicImplications.Top.inn hG) (RamanujanGL6.rankinSelbergRegularity_holds (ClosedImplications.AutomorphicImplications.Top.inn hG)) (ClosedImplications.AutomorphicImplications.Top.sh0 hG) (ClosedImplications.AutomorphicImplications.Top.sh hG) t
    (quad (ClosedImplications.AutomorphicImplications.Top.inn hG) AutomorphicTensorProduct.fl (ClosedImplications.AutomorphicImplications.SymSquareTwistedExteriorOrders.asF hG) SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF (ClosedImplications.SO.M.ac hG) a)) ad) π H)
end CyclicBaseChange
end
section
open NumberField
namespace CyclicBaseChange.C
open SolubleTowers.M (O I hx hB infO)
theorem _root_.ClosedImplications.AutomorphicImplications.C.converseTheoremEntire_of_hypothesis (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ConverseTheoremEntire := converseTheoremEntire_of_simpleSupercuspidal SimpleTraceFormula.simpleSupercuspidal_types (ClosedImplications.SO.M.I hG)
theorem _root_.ClosedImplications.AutomorphicImplications.C.aix (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AIx := aIx (ClosedImplications.AutomorphicImplications.C.converseTheoremEntire_of_hypothesis hG) (UnitaryConverseTheorem.SolubleBaseChangeInduction.up' (ClosedImplications.SO.M.I hG) (ClosedImplications.SO.M.hx hG) (ClosedImplications.SO.M.hB hG) (ClosedImplications.SO.M.O hG).op4.ac) UnitaryConverseTheorem.SolubleBaseChangeInduction.locO UnitaryConverseTheorem.SolubleBaseChangeInduction.monomial_local_factors UnitaryConverseTheorem.SolubleBaseChangeInduction.irrO
theorem _root_.ClosedImplications.AutomorphicImplications.C.bcx (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : BCx := bCx (ClosedImplications.SO.M.I hG) (ClosedImplications.AutomorphicImplications.C.converseTheoremEntire_of_hypothesis hG) UnitaryConverseTheorem.SolubleBaseChangeInduction.monoB UnitaryConverseTheorem.SolubleBaseChangeInduction.irrB
theorem _root_.ClosedImplications.AutomorphicImplications.C.automorphicInduction_totallyComplex_top (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (z : TZc) : UnitaryConverseTheorem.SolubleBaseChangeInduction.ForAllComplexCyclicSteps fun _ _ _ _ _ _ _ _ C => UnitaryConverseTheorem.SolubleBaseChangeInduction.AllAutomorphicInduction C.le := by
  intro k k' _ _ d s σ η C hd g
  have t : IsTotallyComplex k' := g.elim (UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.isTotallyComplex_extension₂ C.le) (·.2)
  refine (ClosedImplications.AutomorphicImplications.C.aix hG) k k' d s σ η C hd g ?_ (z k' t)
  rcases g with g | ⟨e, g⟩
  · exact archOcX (ClosedImplications.SO.M.hx hG) archimedeanBoundAllTwists_holds pQ (ClosedImplications.SO.M.infO hG) k k' d s σ η C hd g
  · exact archOmX (ClosedImplications.SO.M.hx hG) archimedeanBoundAllTwists_holds pQ (UnitaryWhittaker.infinitesimalCharacter_baseChange_totallyComplex (ClosedImplications.SO.M.hx hG)) k k' d s σ η C hd e g
theorem _root_.ClosedImplications.AutomorphicImplications.C.arthur_clozel_induction_baseChange (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (𝒜 : CharactersWithLocalConditions.Fld → Prop) (z : TZc) (z' : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], 𝒜 k → CriticalStripHolomorphy k) : ArthurClozelTotallyComplex 𝒜 := by
  intro k k' _ _ d s σ η C hd a g
  have AI := (ClosedImplications.AutomorphicImplications.C.automorphicInduction_totallyComplex_top hG) z k k' d s σ η C hd g
  have BC : UnitaryConverseTheorem.SolubleBaseChangeInduction.AllUnitaryCuspFormsHaveBaseChange C.le := by
    refine (ClosedImplications.AutomorphicImplications.C.bcx hG) k k' d s σ η C hd g ?_ (z' k a) AI
    rcases g with g | ⟨e, g⟩
    · exact archBcX (ClosedImplications.SO.M.hx hG) archimedeanBoundAllTwists_holds pQ (ClosedImplications.SO.M.infO hG) k k' d s σ η C hd g
    · exact archBmX (ClosedImplications.SO.M.hx hG) archimedeanBoundAllTwists_holds pQ (ClosedImplications.SO.M.I hG) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds k k' d s σ η C hd e g
  exact ⟨AI, BC, BaseChangeAndInduction.Main.f33 k k' d s σ η C hd AI BC⟩
theorem _root_.ClosedImplications.AutomorphicImplications.C.auxiliary_case_of_hypotheses (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (z : TZc) : ArthurClozelTotallyComplex TCx := (ClosedImplications.AutomorphicImplications.C.arthur_clozel_induction_baseChange hG) _ z fun k _ h => z k ⟨fun w => by
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff]; exact h _⟩
end CyclicBaseChange.C
end
namespace NonSolubleDescent.B
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.O (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TotallyRealFunctoriality.Open := (ModusPonensForm.LL.LocalLanglandsConsequences.op hG)
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.I (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicTensorProduct.In := (ClosedImplications.AuxiliaryAutomorphy.B.O hG).core.gl
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.au (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AuA := auA (ClosedImplications.AuxiliaryAutomorphy.B.I hG)
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.ia (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : ClassFunctionEmbeddingProperties := inA fsA fsR (ClosedImplications.AuxiliaryAutomorphy.B.au hG) ag fl
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.ins (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Inst := inst (ClosedImplications.AuxiliaryAutomorphy.B.ia hG) (inB fsA fsR fi (ClosedImplications.AuxiliaryAutomorphy.B.au hG) fl (ClosedImplications.AuxiliaryAutomorphy.B.ia hG) (ClosedImplications.AuxiliaryAutomorphy.B.O hG).aiW (ClosedImplications.AuxiliaryAutomorphy.B.O hG).bcW) (inC exE fsA fi (ClosedImplications.AuxiliaryAutomorphy.B.au hG) fl (ClosedImplications.AuxiliaryAutomorphy.B.ia hG) BaseChangeAndInduction.Main.poleX (ClosedImplications.AuxiliaryAutomorphy.B.I hG).smo)
  (inD fsA fsR fi (ClosedImplications.AuxiliaryAutomorphy.B.au hG) fl (ClosedImplications.AuxiliaryAutomorphy.B.ia hG) (ClosedImplications.AuxiliaryAutomorphy.B.O hG).aiW (ClosedImplications.AuxiliaryAutomorphy.B.O hG).bcW)
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.fib (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : CuspFormFibres := cuspFormFibres_holds A.fib bas (ClosedImplications.AuxiliaryAutomorphy.B.ins hG) (modEx fsA) fsA (ClosedImplications.AuxiliaryAutomorphy.B.au hG) fl
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.rd (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hT : TwistedTraceFormulaCriterion) : Red := red hT (ClosedImplications.AuxiliaryAutomorphy.B.I hG) (ClosedImplications.AuxiliaryAutomorphy.B.O hG).bcW (ClosedImplications.AuxiliaryAutomorphy.B.O hG).op4.op3.X2' (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG) LocalLanglandsCorrespondence.M.rs LocalLanglandsCorrespondence.M.rf LocalLanglandsCorrespondence.galA
  LocalLanglandsCorrespondence.M.is (ClosedImplications.AuxiliaryAutomorphy.B.au hG) hCj
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.B.desc (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hT : TwistedTraceFormulaCriterion) : CuspFormDescent₂ := cuspFormDescent_holds A.desc A.crc (ClosedImplications.AuxiliaryAutomorphy.B.ins hG) (inR (hilbertNinetyDichotomy_of_extC (SolubleTowers.extC SolubleTowers.extA)) ((ClosedImplications.AuxiliaryAutomorphy.B.rd hG) hT) fsA fsR (ClosedImplications.AuxiliaryAutomorphy.B.au hG) hCj fl (ClosedImplications.AuxiliaryAutomorphy.B.I hG) (ClosedImplications.AuxiliaryAutomorphy.B.I hG).smo)
  (modEx fsA) invariantCharNormTimesFiniteOrder_holds fsA fsR (ClosedImplications.AuxiliaryAutomorphy.B.au hG) ag hCj fl
end NonSolubleDescent.B
namespace NonSolubleDescent
namespace C
open B
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.C.tf (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TwistedTraceFormulaCriterion := twistedTraceFormulaCriterion_of_inputs simpleTwistedTraceFormula_holds admissibleLeftTranslate_holds (geometricSideVanishes_of_inputs gV gA1 (gT (rT (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) determinantMultiplierProperties_holds) determinantMultiplierProperties_holds) determinantMultiplierProperties_holds (intertwinerPreservesCuspSpace_of_determinantMultiplier determinantMultiplierProperties_holds)
  (separationAwayFromFinitePlaces_of_smo (SimpleTraceFormula.strongMultiplicityOne_of_isobaric₄ (ClosedImplications.AuxiliaryAutomorphy.B.I hG).smo (ClosedImplications.AuxiliaryAutomorphy.B.I hG).glob)) (sPX tz bur) (ell BaseChangeAndInduction.Main.localJacquetLanglandsTransfer_holds exD) nZ fact_holds pLC
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.C.eD (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NumberFieldDescent := numberFieldDescent_holds ((ClosedImplications.AuxiliaryAutomorphy.B.desc hG) (ClosedImplications.AuxiliaryAutomorphy.C.tf hG)) bM bP formsTransferToModel_holds (fsC fl) fsA fsR (ClosedImplications.AuxiliaryAutomorphy.B.au hG)
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.C.eF (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NumberFieldFibres := numberFieldFibres_holds (ClosedImplications.AuxiliaryAutomorphy.B.fib hG) (fibB fsA fsR fl (ClosedImplications.AuxiliaryAutomorphy.B.au hG)) bM bP formsTransferToModel_holds (fsT fl) (fsC fl) (fsN fi) fsA fsR (ClosedImplications.AuxiliaryAutomorphy.B.au hG) fl
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.C.eT (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : EndT := endT bM bP formsTransferToModel_holds (fsC fl) fsA fsR (ClosedImplications.AuxiliaryAutomorphy.B.au hG) ag (ClosedImplications.AuxiliaryAutomorphy.B.fib hG) fl
end C
theorem _root_.ClosedImplications.AuxiliaryAutomorphy.main (hG : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : NonSolubleDescentTheorem := fun F L _ _ _ _ _ _ h => ⟨(ClosedImplications.AuxiliaryAutomorphy.C.eD hG) F L h, (ClosedImplications.AuxiliaryAutomorphy.C.eT hG) F L h, (ClosedImplications.AuxiliaryAutomorphy.C.eF hG) F L h⟩
end NonSolubleDescent
