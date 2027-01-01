import ArtinConjecture.GaloisFields.Assembly.InductionBaseChange.Main
import ArtinConjecture.SolubleLayers.AutomorphicForms.ConductorBounds.StepBound
import ArtinConjecture.SolubleLayers.Main.Layers.Main
namespace ArtinAllFields.EF.Top
open ArtinSoluble ArtinSoluble.Main.Wide

theorem nodes : Nodes := by
  obtain ⟨hL, hL2, -⟩ := ArtinGalois.EJ.jLent_holds
  have familyExistence := ArtinGalois.ComparisonReductions.familyExistenceOfLocalGlobal_holds hL2
  have loc := ArtinGalois.ComparisonReductions.nLoc_holds hL2 hL hL2.cond hL2.checks
  have lEpsilon := ArtinGalois.LocalConstantReductions.lEpsilonComparisonReduction_holds loc hL.fn.1.1 familyExistence
  have induction := ArtinGalois.EN.inductionComparisonReduction_holds hL.fn.1.1
  have brOps : ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison := ⟨familyExistence, lEpsilon, induction⟩
  have operations := ArtinGalois.EN.nOpsEx_holds hL.fn.1.1
  have wda := ArtinGalois.EL.weilRepFirstReduction_holds hL.fn.1.1
  have wdc := ArtinGalois.EL.weilRepThirdReduction_holds hL.fn.1.1 wda
  have heckeExtension := ArtinGalois.LocalGlobalCompatibilityInputs.extC_holds
  have density := ArtinGalois.EN.nDens_holds heckeExtension
  have main := X.ConductorStepBounds.Bd.ins.main
  have heckeForm := ArtinGalois.LocalGlobalCompatibilityInputs.hkForm_holds
  have base := X.ConductorStepBounds.Bd.ins.base
  have inducedTrace := ArtinGalois.InducedFamilyCharacter.nIndTr_holds hL.fn.1.1
  have ranks := ArtinGalois.FamilyRanksAndTraces.nRanks_holds hL.fn.1.1
  have artinInduction := ArtinGalois.ArtinFamilyInduction.artinInductionReduction_holds hL.fn.1.1 inducedTrace ranks wda
  have ops := X.ConductorStepBounds.Bd.ins.ops
  have sa := ArtinGalois.ComparisonReductions.strong_artin_reduction_holds hL2 hL brOps
  have ib := ArtinGalois.ComparisonReductions.induction_base_change_reduction_holds hL2 hL brOps
  have funSum := ArtinGalois.LocalConstantReductions.nFunSum_holds loc main base ops
  have monomialSmall := ArtinGalois.LocalConstantReductions.monomialSmallReduction_holds loc main base ops funSum
  have mackey := ArtinGalois.ConditionalReductions.nMackeyF_holds inducedTrace hL.fn.1.1
  have monomialTensor := ArtinGalois.ConditionalReductions.monomialTensorReduction_holds ArtinGalois.EL.weilRepThirdReduction_holds main base ops
      mackey
  have artinMonomial := ArtinGalois.ConditionalReductions.artinMonomialReduction_holds artinInduction main base ops
  have monoFun : ArtinGalois.E.MonoFun := ⟨monomialSmall, monomialTensor, artinMonomial⟩
  have funGam := ArtinGalois.LocalConstantReductions.nFunGam_holds loc hL.fn.1.1
  have noCommonPole := ArtinGalois.E.smallParameterNoCommonPole_holds
  have e22 := X.ConductorStepBounds.Bd.ins.e22
  have isoOfTrace := ArtinGalois.E.smallIsoOfTraceEq_holds
  have exactOf := ArtinGalois.EN.nExactOf_holds main base ops isoOfTrace
  have brauer := ArtinGalois.ConditionalReductions.nBrauerD_holds artinInduction main base ops
  have virtualSum := ArtinGalois.EN.virtualSumReduction_holds main base ops brauer
  have cuspidalAE := ArtinGalois.LocalConstantInductionReductions.cuspidalAEReduction_holds loc main base ops monoFun funGam funSum e22 virtualSum
  have strongArtin := ArtinGalois.LocalConstantReductions.strongArtinReduction_holds loc main base ops monoFun funGam funSum isoOfTrace e22 cuspidalAE
  have wdb := ArtinGalois.EL.weilRepSecondReduction_holds hL.fn.1.1 wda
  have monomialFactor := ArtinGalois.ConditionalReductions.monomialFactorReduction_holds wdb loc main base ops monoFun e22
  have centralCharacter := ArtinGalois.ConverseCentralCharacter.centralCharacterArchimedeanData_holds
  have niceTwist := ArtinGaloisProofs.ConverseTheoremNiceness.twistP_holds
  have eulerExtension := ArtinGaloisProofs.ConverseTheoremNiceness.eulerProductExtension_holds
  have growth := ArtinGaloisProofs.ConverseTheoremNiceness.phragmenLindelofGrowth_holds
  have niceness := ArtinGalois.ConditionalReductions.nNiceK_holds niceTwist eulerExtension growth
  have back := ArtinGalois.ConverseCentralCharacter.back_holds
  have converse := ArtinGalois.ConverseTheoremRankAtLeastTwo.converseRankGeTwoReduction_holds centralCharacter niceness back hL2 loc hL brOps main ops
  have conductor := ArtinGalois.LocalConstantReductions.nCondInd2_holds loc hL.fn.1.1 operations
  have deepCharacters := ArtinGalois.EN.nDeep_holds density heckeForm
  have swap := ArtinGalois.ConditionalReductions.nSwap0_holds ArtinGalois.EL.weilRepFourthReduction_holds loc main base ops deepCharacters funGam
      funSum noCommonPole e22
  have e23 := ArtinGalois.EN.localParameterPropositionReduction_holds main base
  exact ⟨⟨hL, hL2, main, loc, base, ops⟩, funSum, funGam, converse, conductor, swap, wdb, wdc, ranks, e22, e23, exactOf, strongArtin, monomialFactor,
      sa, ib⟩

end ArtinAllFields.EF.Top
