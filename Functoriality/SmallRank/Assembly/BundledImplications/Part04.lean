import Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Functoriality.SmallRank.Assembly.BundledImplications.Part03
set_option linter.unusedSectionVars false
section
namespace QuaternionJacquetLanglands
theorem _root_.BundledImplications.L.BundledTotallyRealBaseChange.totallyRealBaseChangeCuspidal_of_bundle (hG : _root_.BundledImplications.A2) : WeightTwoTotallyRealBaseChangeCuspidal :=
  (BundledImplications.L.BundledTotallyRealBaseChange.baseChange_totallyReal_of_inputs hG) BaseChangeAndInduction.Main.glob ⟨(BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hG), BundledImplications.K.tensorProduct_hypotheses_of hG, LocalLanglandsCorrespondence.galA, LocalLanglandsCorrespondence.galB LocalLanglandsCorrespondence.galA⟩ (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.recT (BundledImplications.L.BundledAutomorphicImplications.tb0 hG)
end QuaternionJacquetLanglands
end
section
namespace QuaternionJacquetLanglands.U
theorem _root_.BundledImplications.L.BundledTotallyRealBaseChange.U.totallyRealBaseChangeCuspidal_of_bundle_restated (hG : _root_.BundledImplications.A2) : WeightTwoTotallyRealBaseChangeCuspidal := (BundledImplications.L.BundledTotallyRealBaseChange.totallyRealBaseChangeCuspidal_of_bundle hG)
end QuaternionJacquetLanglands.U
end
section
namespace HilbertGaloisRepresentation.A.M
open CyclicBaseChange.T in
theorem _root_.BundledImplications.L.BundledAuxiliaryAscent.A.M.locT (hG : _root_.BundledImplications.A2) : SplitPlaceLocalDictionary := HilbertGaloisRepresentation.A.splitPlaceLocalDictionary_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.recS (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.recT QuaternionJacquetLanglands.U.quaternion_fixed_vector_globalization QuaternionJacquetLanglands.U.uRes
open CyclicBaseChange.T in
theorem _root_.BundledImplications.L.BundledAuxiliaryAscent.A.M.upT (hG : _root_.BundledImplications.A2) (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) : UpT := HilbertGaloisRepresentation.A.upT (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.X2' (BundledImplications.L.BundledTotallyRealBaseChange.U.totallyRealBaseChangeCuspidal_of_bundle_restated hG) ji QuaternionJacquetLanglands.U.ss QuaternionJacquetLanglands.U.uRes QuaternionJacquetLanglands.U.quaternion_fixed_vector_globalization
theorem _root_.BundledImplications.L.BundledAuxiliaryAscent.A.M.key (hG : _root_.BundledImplications.A2) (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) (h : GaloisRepSupercuspidalPlace) : Key := HilbertGaloisRepresentation.A.key QuaternionJacquetLanglands.U.uRes (g0 h) (BundledImplications.L.BundledAuxiliaryAscent.A.M.locT hG) aeS fld ((BundledImplications.L.BundledAuxiliaryAscent.A.M.upT hG) ji)
end HilbertGaloisRepresentation.A.M
end
section
namespace SolubleTowers.M
open UnitaryConverseTheorem.SolubleBaseChangeInduction
theorem _root_.BundledImplications.L.SO.M.O (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.Open := (BundledImplications.K.LL.LocalLanglandsResults.op hG)
theorem _root_.BundledImplications.L.SO.M.I (hG : _root_.BundledImplications.A2) : AutomorphicTensorProduct.In := (BundledImplications.L.SO.M.O hG).core.gl
theorem _root_.BundledImplications.L.SO.M.hx (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.MbX := ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general (BundledImplications.L.SO.M.O hG).mb
theorem _root_.BundledImplications.L.SO.M.hB (hG : _root_.BundledImplications.A2) : ArchimedeanWhittakerTheory.R.BlockParameterFunctionalEquation := TotallyRealFunctoriality.archB_of (BundledImplications.L.SO.M.O hG).ab
theorem _root_.BundledImplications.L.SO.M.t4f (hG : _root_.BundledImplications.A2) : TensorProductLocalParameters.T4f := CMBaseChange.t4F (BundledImplications.L.SO.M.O hG).core (BundledImplications.L.SO.M.O hG).tt2
theorem _root_.BundledImplications.L.SO.M.t4i (hG : _root_.BundledImplications.A2) : TensorProductLocalParameters.T4i := (BundledImplications.L.SO.M.O hG).op4.op1.t4i
theorem _root_.BundledImplications.L.SO.M.infO (hG : _root_.BundledImplications.A2) : WeakBaseChangeInfinitesimalCharacter := inf' (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.hx hG) (BundledImplications.L.SO.M.hB hG) (BundledImplications.L.SO.M.O hG).op4.ac
theorem _root_.BundledImplications.L.SO.M.tU (hG : _root_.BundledImplications.A2) : TemperedCyclicDescent := temperedCyclicDescent_of_temperedIffHalfIntegral (up' (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.hx hG) (BundledImplications.L.SO.M.hB hG) (BundledImplications.L.SO.M.O hG).op4.ac) (BundledImplications.L.SO.M.infO hG) tpInf
theorem _root_.BundledImplications.L.SO.M.tB (hG : _root_.BundledImplications.A2) : TemperedFromInduction := temperedFromInduction_of_halfIntegral (CMBaseChange.ramanujan_almost_all_rank_le_five (BundledImplications.L.SO.M.O hG).core) (BundledImplications.L.SO.M.t4i hG) tpInf
theorem _root_.BundledImplications.L.SO.M.automorphic_induction_of_bundled_hypothesis (hG : _root_.BundledImplications.A2) : AIo := ai' (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.hx hG) (BundledImplications.L.SO.M.hB hG) (BundledImplications.L.SO.M.O hG).op4.ac
theorem _root_.BundledImplications.L.SO.M.bco (hG : _root_.BundledImplications.A2) : BaseChangeOfAutomorphicInduction := bc' (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.hx hG) (BundledImplications.L.SO.M.hB hG) (BundledImplications.L.SO.M.O hG).op4.ac
theorem _root_.BundledImplications.L.SO.M.core (hG : _root_.BundledImplications.A2) : Core := core' (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.hx hG) (BundledImplications.L.SO.M.hB hG) (BundledImplications.L.SO.M.O hG).op4.ac (AutomorphicTensorProduct.finalT1 (BundledImplications.L.SO.M.O hG).core) (CMBaseChange.ramanujan_almost_all_rank_le_five (BundledImplications.L.SO.M.O hG).core) (BundledImplications.L.SO.M.t4f hG) (BundledImplications.L.SO.M.t4i hG)
theorem _root_.BundledImplications.L.SO.M.arthur_clozel_induction_baseChange (hG : _root_.BundledImplications.A2) : ComplexCyclicInductionAndBaseChange := aCo (temperedOverAdmissible_of_descent_of_induction fieldX tpInf (BundledImplications.L.SO.M.infO hG) (BundledImplications.L.SO.M.tU hG) (BundledImplications.L.SO.M.tB hG) (BundledImplications.L.SO.M.automorphic_induction_of_bundled_hypothesis hG) (BundledImplications.L.SO.M.bco hG) locEx) (BundledImplications.L.SO.M.automorphic_induction_of_bundled_hypothesis hG) (BundledImplications.L.SO.M.bco hG) twF
theorem _root_.BundledImplications.L.SO.M.ac (hG : _root_.BundledImplications.A2) : CyclicInductionAndBaseChange := aC (BundledImplications.L.SO.M.arthur_clozel_induction_baseChange hG) qe cmp twF
end SolubleTowers.M
end
section
namespace SolubleTowers.M
theorem _root_.BundledImplications.L.SO.M.mA (hG : _root_.BundledImplications.A2) : MtA := Sh.mtA (BundledImplications.L.SO.M.I hG)
theorem _root_.BundledImplications.L.SO.M.xU (hG : _root_.BundledImplications.A2) : ExU := Sh.exU (BundledImplications.L.SO.M.I hG) (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hG)
theorem _root_.BundledImplications.L.SO.M.rf (hG : _root_.BundledImplications.A2) : Ref := ref (BundledImplications.L.SO.M.I hG) monI (BundledImplications.L.SO.M.xU hG) (wXb (BundledImplications.L.SO.M.I hG)) art mtE
end SolubleTowers.M
end
section
namespace SolubleTowers
open M
theorem _root_.BundledImplications.L.SO.M.ab (hG : _root_.BundledImplications.A2) : ContragredientTransport := contragredientTransport_of_hypotheses automorphicTransferInputs_holds (BundledImplications.L.SO.M.xU hG) (lFac (BundledImplications.L.SO.M.I hG) (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hG)) (BundledImplications.L.SO.M.mA hG) mtE (BundledImplications.K.AuxiliaryResults.intL hG) ArtinSatoTate.frobeniusContragredientCompat₂ (ArtinSatoTate.nonTriv ArtinSatoTate.openKer (ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds)) ArtinSatoTate.openKer
  ArtinSatoTate.roots ArtinSatoTate.hol (ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds)
end SolubleTowers
end
section
open NumberField Filter
namespace CyclicBaseChange
open TotallyRealFunctoriality (ofUnitaryCusp)
namespace Top
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.o3 (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.FunctorialityHypotheses := (BundledImplications.K.LL.LocalLanglandsResults.op hG).op4.op3
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.o2 (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.FunctorialityClauseHypotheses := (BundledImplications.L.BundledAutomorphicImplications.Top.o3 hG).op2
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.inn (hG : _root_.BundledImplications.A2) : AutomorphicTensorProduct.In := (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).core.gl
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.hy (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.TemperednessDescent.Hy := ⟨(BundledImplications.L.BundledAutomorphicImplications.Top.inn hG), (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).sch, TotallyRealFunctoriality.v4, (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).toOp1.bcN, (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).smF, TotallyRealFunctoriality.inf4 (BundledImplications.L.BundledAutomorphicImplications.Top.inn hG) (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).mb, CMBaseChange.t4F (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).core (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).tt2, (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).t4i, RankinSelbergTheory.Main.ms⟩
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.sh0 (hG : _root_.BundledImplications.A2) : ExtremalShiftBound := CyclicBaseChange.sh0 (BundledImplications.L.BundledAutomorphicImplications.Top.inn hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.sym (hG : _root_.BundledImplications.A2) : Sym := CyclicBaseChange.symS (BundledImplications.L.BundledAutomorphicImplications.Top.inn hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.sh (hG : _root_.BundledImplications.A2) : Sh := CyclicBaseChange.sh (BundledImplications.L.BundledAutomorphicImplications.Top.sh0 hG) (BundledImplications.L.BundledAutomorphicImplications.Top.sym hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.delT (hG : _root_.BundledImplications.A2) : ExponentBelowHalfExists := CyclicBaseChange.delT (BundledImplications.L.BundledAutomorphicImplications.Top.inn hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.pow (hG : _root_.BundledImplications.A2) : Pow := CyclicBaseChange.pow (BundledImplications.L.BundledAutomorphicImplications.Top.inn hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.tGx (hG : _root_.BundledImplications.A2) : TGx := CyclicBaseChange.tGx (BundledImplications.K.LL.LocalLanglandsResults.tensor hG).1 (BundledImplications.K.LL.LocalLanglandsResults.tensor hG).2
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.invI (hG : _root_.BundledImplications.A2) : InfiniteExponentInvariance := CyclicBaseChange.invI (BundledImplications.L.BundledAutomorphicImplications.Top.inn hG) (CMBaseChange.ArchimedeanSeparation.aux_statement_of_cm_statement (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).mb)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.cls (hG : _root_.BundledImplications.A2) : Cls := CyclicBaseChange.cls (BundledImplications.L.BundledAutomorphicImplications.Top.inn hG) (BundledImplications.L.BundledAutomorphicImplications.Top.sym hG) (BundledImplications.L.BundledAutomorphicImplications.Top.sh hG) (BundledImplications.L.BundledAutomorphicImplications.Top.delT hG) (BundledImplications.L.BundledAutomorphicImplications.Top.pow hG)
end Top
end CyclicBaseChange
end
section
namespace NonSolubleDescent.B
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.B.O (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.Open := (BundledImplications.K.LL.LocalLanglandsResults.op hG)
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.B.I (hG : _root_.BundledImplications.A2) : AutomorphicTensorProduct.In := (BundledImplications.L.BundledAuxiliaryAutomorphy.B.O hG).core.gl
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.B.au (hG : _root_.BundledImplications.A2) : AuA := auA (BundledImplications.L.BundledAuxiliaryAutomorphy.B.I hG)
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.B.ia (hG : _root_.BundledImplications.A2) : ClassFunctionEmbeddingProperties := inA fsA fsR (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hG) ag fl
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.B.ins (hG : _root_.BundledImplications.A2) : Inst := inst (BundledImplications.L.BundledAuxiliaryAutomorphy.B.ia hG) (inB fsA fsR fi (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hG) fl (BundledImplications.L.BundledAuxiliaryAutomorphy.B.ia hG) (BundledImplications.L.BundledAuxiliaryAutomorphy.B.O hG).aiW (BundledImplications.L.BundledAuxiliaryAutomorphy.B.O hG).bcW) (inC exE fsA fi (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hG) fl (BundledImplications.L.BundledAuxiliaryAutomorphy.B.ia hG) BaseChangeAndInduction.Main.poleX (BundledImplications.L.BundledAuxiliaryAutomorphy.B.I hG).smo)
  (inD fsA fsR fi (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hG) fl (BundledImplications.L.BundledAuxiliaryAutomorphy.B.ia hG) (BundledImplications.L.BundledAuxiliaryAutomorphy.B.O hG).aiW (BundledImplications.L.BundledAuxiliaryAutomorphy.B.O hG).bcW)
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.B.rd (hG : _root_.BundledImplications.A2) (hT : TwistedTraceFormulaCriterion) : Red := red hT (BundledImplications.L.BundledAuxiliaryAutomorphy.B.I hG) (BundledImplications.L.BundledAuxiliaryAutomorphy.B.O hG).bcW (BundledImplications.L.BundledAuxiliaryAutomorphy.B.O hG).op4.op3.X2' (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂) (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hG) LocalLanglandsCorrespondence.M.rs LocalLanglandsCorrespondence.M.rf LocalLanglandsCorrespondence.galA
  LocalLanglandsCorrespondence.M.is (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hG) hCj
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.B.desc (hG : _root_.BundledImplications.A2) (hT : TwistedTraceFormulaCriterion) : CuspFormDescent₂ := cuspFormDescent_holds A.desc A.crc (BundledImplications.L.BundledAuxiliaryAutomorphy.B.ins hG) (inR (hilbertNinetyDichotomy_of_extC (SolubleTowers.extC SolubleTowers.extA)) ((BundledImplications.L.BundledAuxiliaryAutomorphy.B.rd hG) hT) fsA fsR (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hG) hCj fl (BundledImplications.L.BundledAuxiliaryAutomorphy.B.I hG) (BundledImplications.L.BundledAuxiliaryAutomorphy.B.I hG).smo)
  (modEx fsA) invariantCharNormTimesFiniteOrder_holds fsA fsR (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hG) ag hCj fl
end NonSolubleDescent.B
end
