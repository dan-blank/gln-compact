import ArtinConjecture.GaloisFields.Statements.RankinSelberg.GammaFactor
import ArtinConjecture.GaloisFields.Assembly.CyclicBaseChange.Prerequisites
import ArtinConjecture.GaloisFields.LFunctions.LocalConstants.DeligneLocalConstants
import ArtinConjecture.GaloisFields.LFunctions.LocalConstants.InverseLFactorPolynomial
import ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Main
import ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.Main
import ArtinConjecture.GaloisFields.GaloisRepresentations.ProjectionFormula.Main
import ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinOperations.Main
import ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.Operations
import ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.Induction
import ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.InducedTrivial
import ArtinConjecture.GaloisFields.GaloisRepresentations.RankOneDeterminant.Main
import ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.CharacterGroup
import ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.Splitting
import ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.Main
import ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.Main
import ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.Main
import ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.Restriction
import ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
import ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
import ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.Main
import ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import ArtinConjecture.GaloisFields.Assembly.CyclicBaseChange.PointSequence
import ArtinConjecture.GaloisFields.AutomorphicForms.SatakeParameters.StrongMultiplicityOne
import ArtinConjecture.GaloisFields.Assembly.BaseChange.FieldTowers
import ArtinConjecture.GaloisFields.GaloisRepresentations.MackeyFormula.Unramified
import ArtinConjecture.GaloisFields.AutomorphicForms.SatakeParameters.NearEquivalence
import ArtinConjecture.GaloisFields.Assembly.BaseChange.SolvableCase
import ArtinConjecture.GaloisFields.Assembly.BaseChange.DegreeOneTowers
import ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.GammaQuotient
import ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.SumsTensorsInductions
import ArtinConjecture.GaloisFields.RepresentationTheory.BrauerInduction.IdentityOfFamilies
import ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.infGamS
open ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs

theorem env (hM : Main) : ArtinGalois.DeligneLocalConstants.Loc ∧ ArtinGalois.BaseChangeIntermediate.Base ∧ ArtinGalois.E.Ops ∧ ArtinGalois.E.FunGam ∧ ArtinGalois.BaseChangeIntermediate.FunSum ∧ ArtinGalois.BaseChangeIntermediate.BrauerD ∧
    ArtinGalois.InducedFamilyCharacter.IndTr := by
  obtain ⟨L, L2, -⟩ := ArtinGalois.EJ.jLent_holds
  have hP : ArtinGalois.DeligneLocalConstants.Loc := ArtinGalois.ComparisonReductions.nLoc_holds L2 L L2.cond L2.checks
  have hN : ArtinGalois.BaseChangeIntermediate.NearPar := ArtinGaloisProofs.NearFormParameters.nearPar L L2
  have hD : ArtinGalois.Pair.WeakTransferIffDataEq := ArtinGalois.Pair.weakTransferIffDataEq_holds
  have hA : ArtinGalois.Pair.Adj := ArtinGalois.Pair.adj_holds
  have hS : ArtinGalois.BaseChangeIntermediate.VirtualStrongMultiplicityOne := ArtinGalois.EN.strongMultiplicityOneReduction_holds hM.orth hM.lrs hA
  have hB : ArtinGalois.BaseChangeIntermediate.Base :=
    { dict := hD, adj := hA, tw := ArtinGalois.InducedDatumApproximation.tw_holds, hk := ArtinGalois.LocalGlobalCompatibilityInputs.hkForm_holds, ip := ArtinGalois.EN.innerProductOfAdjoint_holds hA,
      smo := hS, towers := ArtinGalois.EN.nTowers_holds, mackey := ArtinGalois.EN.nMackey_holds, nearPar := hN,
      solC := ArtinGalois.EN.solvable_baseChange_reduction hM hD hS hN, towOne := ArtinGalois.EN.nTowOne_holds hM hD ArtinGalois.InducedDatumApproximation.tw_holds hN }
  have hR : ArtinGalois.EL.R1 := ArtinGalois.EL.rankOneReduction_holds hM hN ArtinGalois.LocalGlobalCompatibilityInputs.hkForm_holds ArtinGalois.InducedDatumApproximation.tw_holds
  have hT : ArtinGalois.InducedFamilyCharacter.IndTr := ArtinGalois.InducedFamilyCharacter.nIndTr_holds hM.llc
  have hI : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility := ArtinGalois.ArtinFamilyInduction.artinInductionReduction_holds hM.llc hT (ArtinGalois.FamilyRanksAndTraces.nRanks_holds hM.llc) (ArtinGalois.EL.weilRepFirstReduction_holds hM.llc)
  have hX : ArtinGalois.E.OpsEx := ArtinGalois.EN.nOpsEx_holds hM.llc
  have hJ : ArtinGalois.E.OpsProj := ArtinGalois.EN.nOpsProj_holds hM.llc
  have hO1 : ArtinGalois.InducedDeterminant.DetOne := ArtinGalois.InducedDeterminant.nDetOne_holds hM hB hX hJ hI
  have hSp : ArtinGalois.InducedDeterminant.IndSplit := ArtinGalois.InducedDeterminant.nIndSplit_holds hM.llc
  have hG : ArtinGalois.InducedDeterminant.DetGrp := ArtinGalois.InducedDeterminant.nDetGrp_holds hM hB hX hR
  have hRk : ArtinGalois.InducedDeterminant.DetRk1 :=
    ArtinGalois.InducedDeterminant.nDetRk1_holds hP hM hB hX hR ArtinGalois.InducedDeterminant.heckeCharacterRestriction₂_holds hO1 hG hSp ArtinGaloisProofs.e_loc3.directSumDetLFactor_holds
  have hDI := ArtinGalois.ConditionalReductions.nDetInd_holds hO1 hRk hG hSp hP hM hB
  have hO : ArtinGalois.E.Ops := ⟨hX, ArtinGalois.EN.nOpsKeep_holds hM hB hX hDI, hJ, ArtinGalois.ConditionalReductions.artinOperationsReduction_holds hI hM hB hX,
    ArtinGalois.LocalConstantReductions.nOpsFE_holds hP hM.llc hX⟩
  exact ⟨hP, hB, hO, ArtinGalois.LocalConstantReductions.nFunGam_holds hP hM.llc, ArtinGalois.LocalConstantReductions.nFunSum_holds hP hM hB hO,
    ArtinGalois.ConditionalReductions.nBrauerD_holds hI hM hB hO, hT⟩



end ArtinGaloisProofs.infGamS
