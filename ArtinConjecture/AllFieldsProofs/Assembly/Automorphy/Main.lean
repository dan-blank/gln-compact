import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Main
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.DualTwist.Main
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.KoszulTower
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.FrobeniusCoefficients
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.Main
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.WildPlaces.Main
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.StageComplexes.Comparison
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Averaging.PrincipalLevel
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.StageComplexes.Main
import ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.SmoothReductions
import ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.BaseChange
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.WildPlaces.OrdinaryIsogeny
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.AlgebraicModule.CompactInduction
import ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
import ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Ordinary
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.AlgebraicModule.IwahoriAction
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.StageComplexes.DifferentialGradedModule
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.AlgebraicModule.Statements
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.AlgebraicModule.SmoothFreeRepresentation
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.ParabolicSystem
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.CoefficientSystem
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.InducedTower
import ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Patching
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.DeepPrimes
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.SharpFunctor
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.Basic
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Main
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Defs
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Statements
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.DeepPrimesStatements
import ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Statement
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.StageComplexes.Statements
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.CohomologyStatement
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.Statements
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.Statements
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.LevelStatements
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.Statements
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Averaging.Statements
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.IsobaricSumStatement
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.PatchedAbsence
import ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Main
import ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.CompactInduction
import ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Annihilation
import ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.NullHomotopyBaseChange
import ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.ShrinkingLevel
import ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.CompactInductionCoefficients
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.StageComplexes.IsomorphismTransfer
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.TensorDecomposition
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.DevissageToCohomology
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.Main
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.ExactSequences
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.AbsenceExactSequence
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.BarResolutionKilling
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.ChainCochainPairing
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.Main
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Averaging.KillingCompatibility
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Averaging.Main
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.SphericalActionAtLevel
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.FieldEquality
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.FixedTamePlaces
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.SphericalActionPrincipalLevel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ThetaMeasures.EfAuto.AutomorphyAssembly

theorem chartZeroIn : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.ChartZeroIn := by
  intro p N _ K R ι _ _ _ _ _ g η I hc h2 hz
  first
  | exact ArtinAllFields.EF.Sh.IsChart.zero hc h2 hz | exact ArtinAllFields.EF.Sh.IsChart.zero h2 hz | exact ArtinAllFields.EF.Sh.IsChart.zero hz
  | exact ArtinAllFields.EF.Sh.IsChart.zero (N := N) hc h2 hz | exact ArtinAllFields.EF.Sh.IsChart.zero (N := N) h2 hz
  | exact ArtinAllFields.EF.Sh.IsChart.zero (N := N) hz | exact hc.zero (N := N) h2 hz | exact hc.zero (N := N) hz

theorem ordIn : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.OrdIn := by
  intro p N _ _ K _ _ V 𝒱 k X
  first
  | exact V.ordinary | exact ArtinAllFields.EF.An.Places.ordinary V 𝒱 k X | exact V.ordinary (𝒱 := 𝒱) (k := k) (X := X)
  | exact ArtinAllFields.EF.An.Places.ordinary (V := V) (𝒱 := 𝒱) (k := k) (X := X)

theorem step1L : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.Step1L :=
  ArtinAllFieldsProofs.EfAuto.fa.Step1J_holds chartZeroIn ordIn ArtinAllFieldsProofs.EfAuto.fa.S1Sharp_holds ArtinAllFieldsProofs.EfAuto.fa.S1Deep_holds (ArtinAllFieldsProofs.EfAuto.AlgebraicModule.algebraicModuleOfActionAndRep_holds ArtinAllFieldsProofs.EfAuto.AlgebraicModule.algebraicModuleRowAction_holds ArtinAllFieldsProofs.EfAuto.AlgebraicModule.algebraicModuleTensorRep_holds) ArtinAllFieldsProofs.EfAuto.fa.S1Tower_holds
    ArtinAllFieldsProofs.EfAuto.fa.S1Whole_holds ArtinAllFieldsProofs.EfAuto.fa.ordinaryAtOffPlaces_holds ArtinAllFieldsProofs.EfAuto.fa.S1OffOrd_holds ArtinAllFieldsProofs.EfAuto.fa.S1OffCone_holds ArtinAllFieldsProofs.EfAuto.fa.S1OffLat_holds

theorem step2L : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.Step2L :=
  ThetaMeasures.EfAuto.CharacteristicZeroChains.step2J_holds ThetaMeasures.EfAuto.CharacteristicZeroChains.s2Valid_holds ThetaMeasures.EfAuto.CharacteristicZeroChains.ChainBaseChange.chainsFreeAndBaseChange_holds ThetaMeasures.EfAuto.CharacteristicZeroChains.s2Kill_holds
    ThetaMeasures.EfAuto.CharacteristicZeroChains.s2NullBC_holds ThetaMeasures.EfAuto.CharacteristicZeroChains.s2Smooth_holds
    (ArtinAllFieldsProofs.EfAuto.StageDecomposition.s2StageJ_holds ThetaMeasures.EfAuto.CharacteristicZeroChains.s2Coef_holds ArtinAllFieldsProofs.EfAuto.StageDecomposition.s2Bridge_holds ArtinAllFieldsProofs.EfAuto.StageDecomposition.dgHomotopyOnComplex_holds ArtinAllFieldsProofs.EfAuto.StageDecomposition.s2IsoNull_holds)
    ThetaMeasures.EfAuto.CharacteristicZeroChains.s2Patch_holds ThetaMeasures.EfAuto.CharacteristicZeroChains.s2Shrink_holds

theorem step12 : ArtinAllFieldsProofs.EfAuto.Step12 :=
  ArtinAllFieldsProofs.EfAuto.fa.Step12J_holds step1L step2L

theorem step34 : ArtinAllFieldsProofs.EfAuto.Step34 :=
  ArtinAllFieldsProofs.EfAuto.br.Step34J_holds
    (ArtinAllFieldsProofs.EfAuto.CohomologyComparison.Step3J_holds ArtinAllFieldsProofs.EfAuto.yBasic_holds ArtinAllFieldsProofs.EfAuto.yExact_holds ArtinAllFieldsProofs.EfAuto.absentSES_holds)
    ArtinAllFieldsProofs.EfAuto.yZeroRes_holds ArtinAllFieldsProofs.EfAuto.barKills_holds ArtinAllFieldsProofs.EfAuto.dualKills_holds
    (ArtinAllFieldsProofs.EfAuto.br.CohBridgeJ_holds ArtinAllFieldsProofs.EfAuto.dualTwist_holds
      (ArtinAllFieldsProofs.EfAuto.AverageP.averageJ_holds ArtinAllFieldsProofs.EfAuto.AverageP.avgKill_holds ArtinAllFieldsProofs.EfAuto.AverageP.averageHeckeCompatibility_holds ArtinAllFieldsProofs.EfAuto.CohomologyComparison.LevelAveraging₂.avgLevel_holds)
      ArtinAllFieldsProofs.EfAuto.CohomologyComparison.sphExistJ_holds)
    ArtinAllFieldsProofs.EfAuto.coefFacts_holds ArtinAllFieldsProofs.EfAuto.fieldEq_holds ArtinAllFieldsProofs.EfAuto.fixedCover_holds ArtinAllFieldsProofs.EfAuto.frobMatch_holds ArtinAllFieldsProofs.EfAuto.sphExist_holds

end ThetaMeasures.EfAuto.AutomorphyAssembly
