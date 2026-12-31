import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.UnitValues
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.Main
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.NumberFields.Window.Main
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Lattices.LengthsOfValues.Main
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.ComplexPlace.ComplexModules
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part03
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part06
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part08
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ChangeOfCentreEnv
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.SmallPowersEnv
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Main
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.SidesLiftsCentralMaps
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.CharacterApproximation.Main
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodesLiftCharts
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Statement
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part11
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.Main
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.Main
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ExtensionAndOrthogonality
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.Main
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.MoveLaws
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Reduction
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Sides
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.Main
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.Main
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.DegreeOnePoint.AllDegrees
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Main
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.MainEnv
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ImageEnv
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.Main
import AbelianVarieties.MumfordTate.TateForms.Parts.Part04
import AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Main

namespace TranscendenceDegreeOne.Two
open TranscendenceDegreeOne.E
theorem cones.{u} : (MeanIndependentOfCopySet.{u} ∧ OffStatement.{u} ∧ CommutatorBesideFreeSource.{u} ∧ ConstantsTimesColumns.{u} ∧ ShiftedPointFar.{u} ∧ DistanceToMeanNonexpanding.{u} ∧ ColumnShiftStatement.{u} ∧ MeanOfShiftsStatement.{u} ∧ GradedPointExchangeMap.{u} ∧
    MeanStatement.{u} ∧ ConeEndCount.{u}) ∧ PeriodBoundChainProperty ∧ MumfordTateTateForms.LU.BasStmt ∧ BlocksOfFixedPointsAndMeans := ⟨cone_end, chainStmt, MumfordTateTateForms.LU.basStmt, blocks_of_fixed_points_and_means⟩
theorem regs : PartsDef34 := regsStmt
theorem hull : HullPointLaws := hullPointLaws_holds
theorem jets : JetProperty := jetProperty_holds
theorem sideOperationFacts_statement : BasicLawsStatement := basicLawsStatement_holds
theorem more : Ca.CarrierOrthogonalityProperty := Ca.sides_lifts_central_maps sideOperationFacts_statement jets
theorem und : MovesAndCarriersStatement := character_approximation_of_jet jets sideOperationFacts_statement
theorem ort : Ca.CarrierOrthogonality := Ca.carrierOrthogonality_of_jets_and_lifts jets sideOperationFacts_statement more
theorem car : CarrierStatement := Ca.carrierProperty_holds sideOperationFacts_statement und regs more ort
theorem nod : NodesStatement := nodes_of_register_and_names registerStatement_holds names_shifts_exchanges
theorem lift : NodeLiftStatement := lift_statement_holds
theorem deep : DeepLevelStatement := deepStmt sideOperationFacts_statement regs lift
theorem whittakerProperty : WholeJetsIsometricOnLow := whole_jets_isometric_on_low
theorem bar : ValueAlongCurveStatement := bar_all whittakerProperty whole_jets_laws whole_jets_are_images
theorem cut : MumfordTateTateForms.LU.S.TruncationSmallJet ∧ MumfordTateTateForms.LU.S.TruncatedSeriesPolynomial ∧ MumfordTateTateForms.LU.S.TruncationLowPolynomialProperty :=
  cut_and_truncatedSeriesPolynomial_and_low
theorem ats : AtomsStatement ∧ OrdStmt := ⟨SA.auxiliary_statement_holds₇, SA.order_statement_holds⟩
theorem smallJetsStatement_holds : SmallJetsStatement := SB.smallJets_of_wholeJetsIsometricOnLow whittakerProperty
theorem some : TameFramesAlongScalesExist ∧ ScaleDataExist ∧ PtStmt ∧ LocalDataExist₂ := ⟨parts_lemma71, parts_lemma85, point_proposition window_proposition, local_change_of_centre⟩
end TranscendenceDegreeOne.Two
