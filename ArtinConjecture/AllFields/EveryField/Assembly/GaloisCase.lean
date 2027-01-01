import ArtinConjecture.AllFields.EveryField.Assembly.TransferLemmas
namespace ArtinAllFields.EF.Top
open ArtinSoluble ArtinSoluble.Main.Wide

/-- Once every field that is Galois over `ℚ` is inducible, the main theorems for Galois fields follow, and so does weak induction between any two inducible fields. -/
theorem galoisMain_and_weakInductionExists (I : Nodes) (h : ArtinGalois.ConverseMainTheoremsReduction.GaloisInducibilityHypothesis) :
    ArtinGalois.Head.Main ∧ ArtinGalois.E.WeakInductionExists := by
  have familyExistence := ArtinGalois.ComparisonReductions.familyExistenceOfLocalGlobal_holds I.lent2
  have wda := ArtinGalois.EL.weilRepFirstReduction_holds I.main.llc
  have heckeExtension := ArtinGalois.LocalGlobalCompatibilityInputs.extC_holds
  have density := ArtinGalois.EN.nDens_holds heckeExtension
  have inducedTrace := ArtinGalois.InducedFamilyCharacter.nIndTr_holds I.main.llc
  have artinInduction := ArtinGalois.ArtinFamilyInduction.artinInductionReduction_holds I.main.llc inducedTrace I.ranks wda
  have monomialSmall := ArtinGalois.LocalConstantReductions.monomialSmallReduction_holds I.loc I.main I.base I.ops I.funSum
  have mackey := ArtinGalois.ConditionalReductions.nMackeyF_holds inducedTrace I.main.llc
  have monomialTensor := ArtinGalois.ConditionalReductions.monomialTensorReduction_holds ArtinGalois.EL.weilRepThirdReduction_holds I.main I.base
      I.ops mackey
  have artinMonomial := ArtinGalois.ConditionalReductions.artinMonomialReduction_holds artinInduction I.main I.base I.ops
  have monoFun : ArtinGalois.E.MonoFun := ⟨monomialSmall, monomialTensor, artinMonomial⟩
  have isoOfTrace := ArtinGalois.E.smallIsoOfTraceEq_holds
  have twistVirtualSum := ArtinGalois.EN.characterTwistVirtualSumReduction_holds I.main I.base
  have adaptedCharacters := ArtinGalois.EN.nAdapt_holds density I.main I.base
  have wde := ArtinGalois.AbelianUnramifiedComparison.weilRepFifthReduction_holds I.main.llc wda I.wdb I.wdc
  have degree := ArtinGalois.AbelianUnramifiedComparison.nDeg_holds I.main.llc
  have splittingFields := ArtinGalois.EL.prescribed_splitting_fields_holds
  have l2c := X.ConductorStepBounds.Bd.ins.l2c
  have abelianComparison := ArtinGalois.AbelianUnramifiedComparison.abelianComparisonReduction_holds I.loc I.main I.base I.ops mackey I.funGam
      I.funSum I.e22 l2c wda I.wdb I.wdc degree
  have baseHypothesis := ArtinGalois.GaloisBaseChangeReductions.baseHypothesisOfGaloisHypothesis_holds I.main I.base h
  have inducedCharacter := ArtinGalois.LocalConstantInductionReductions.nIndChar_holds I.loc I.main I.base baseHypothesis I.ops monoFun I.funGam
      I.funSum isoOfTrace I.e22 I.strongArtinUnderHypothesis I.monomialFactorComparison₂
  have inductionLocalGlobal := ArtinGalois.ConditionalReductions.induction_local_global_reduction_holds wda wde degree splittingFields
      abelianComparison I.ranks I.loc I.main I.base I.ops mackey I.funGam I.funSum I.e22 inducedCharacter l2c
  have unramifiedConstituents := ArtinGalois.EN.inertia_multiplicity_reduction_holds I.main I.base I.ops mackey adaptedCharacters inductionLocalGlobal
  have restrictedInduction := ArtinGalois.EN.restrictedInductionSumReduction_holds I.main I.base I.ops twistVirtualSum unramifiedConstituents
  have fibresFinite := ArtinGalois.EN.baseChangeFibresReduction_holds I.main I.base I.ops unramifiedConstituents restrictedInduction
  have weakInductionExists := ArtinGalois.LocalConstantInductionReductions.weakInductionExistsReduction_holds I.loc I.main I.base I.ops
      unramifiedConstituents restrictedInduction fibresFinite
  have ramanujanQ := ArtinGalois.ComparisonReductions.ramanujan_totally_real_reduction I.lent2 I.lent familyExistence
  have boundedInduction := ArtinGalois.LocalConstantReductions.bounded_parameters_reduction_holds I.loc I.main I.base I.ops mackey I.funGam I.funSum
      I.e22
  have galoisBaseChange := ArtinGalois.ConverseTheoremRankAtLeastTwo.galoisBaseChangeOfConverseGeTwo_holds I.wdb I.wdc I.loc I.main I.base I.ops
      I.funSum I.conv ramanujanQ boundedInduction I.cond I.swap I.e23
  have strongArtinGalois := ArtinGalois.GaloisBaseChangeReductions.strongArtinGaloisReduction_holds I.main I.base I.ops monoFun I.funGam I.funSum
      I.e22 I.exactOf I.strongArtinUnderHypothesis I.monomialFactorComparison₂ restrictedInduction weakInductionExists h galoisBaseChange
  have artinDedekind := ArtinGalois.LocalConstantReductions.artinDedekindReduction_holds I.loc I.main I.base baseHypothesis I.ops monoFun
      I.strongArtinUnderHypothesis
  exact ⟨ArtinGalois.GaloisBaseChangeReductions.mainTheoremOfGaloisCase_holds I.lent I.main I.ops ArtinGalois.TopJ.nEmb_holds I.sa I.ib
      strongArtinGalois artinDedekind, weakInductionExists⟩

end ArtinAllFields.EF.Top
