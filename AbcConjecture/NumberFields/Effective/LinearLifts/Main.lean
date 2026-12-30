import AbcConjecture.NumberFields.HeightInequalities.Lifts.NumbersAtPrimes
import AbcConjecture.NumberFields.HeightInequalities.Lifts.AdmissibleScaleNumbers
import AbcConjecture.NumberFields.HeightInequalities.Lifts.ExistsIndependentRenaming
import AbcConjecture.NumberFields.HeightInequalities.Lifts.ProjectionInBall
import AbcConjecture.NumberFields.HeightInequalities.Lifts.ShiftedOrderTransitive
import AbcConjecture.NumberFields.HeightInequalities.Lifts.UpperCutDatum
import AbcConjecture.NumberFields.HeightInequalities.Lifts.LowerCutDatum
import AbcConjecture.NumberFields.HeightInequalities.Lifts.ExistsCutReading
import AbcConjecture.NumberFields.HeightInequalities.Lifts.CutPreservesOrder
import AbcConjecture.NumberFields.HeightInequalities.Lifts.ReadingBetweenJets
import AbcConjecture.NumberFields.HeightInequalities.Lifts.DigitPrefixBox
import AbcConjecture.NumberFields.HeightInequalities.Lifts.PrefixOrder
import AbcConjecture.NumberFields.HeightInequalities.Lifts.DigitPrefixCutDatum
import AbcConjecture.NumberFields.HeightInequalities.Lifts.PrefixMeet
import AbcConjecture.NumberFields.HeightInequalities.Lifts.UpperFamilyFreeDigits
import AbcConjecture.NumberFields.HeightInequalities.Lifts.ExistsUpperFamily
import AbcConjecture.NumberFields.HeightInequalities.Lifts.ExistsMeetReading
import AbcConjecture.NumberFields.HeightInequalities.Lifts.MeetApproximation
import AbcConjecture.NumberFields.HeightInequalities.Lifts.PeriodicMeetBound
import AbcConjecture.NumberFields.HeightInequalities.Lifts.MeetLowerBound
import AbcConjecture.NumberFields.HeightInequalities.Lifts.MeetUpperBound
import AbcConjecture.NumberFields.HeightInequalities.Lifts.SourceOfReading
import AbcConjecture.NumberFields.HeightInequalities.Lifts.FreeFiltrationLowerBound
import AbcConjecture.NumberFields.HeightInequalities.Lifts.BoxSumSummand
import AbcConjecture.NumberFields.HeightInequalities.Lifts.CurveJet
import AbcConjecture.NumberFields.HeightInequalities.Lifts.CurvePair
import AbcConjecture.NumberFields.HeightInequalities.Lifts.CurveLadder
import AbcConjecture.NumberFields.HeightInequalities.Lifts.AboveShift
import AbcConjecture.NumberFields.HeightInequalities.Lifts.AboveCurve
import AbcConjecture.NumberFields.HeightInequalities.Lifts.LadderSource
import AbcConjecture.NumberFields.HeightInequalities.Lifts.ExistsNodes
import AbcConjecture.NumberFields.HeightInequalities.Lifts.RationalIterationStep
import AbcConjecture.NumberFields.HeightInequalities.Lifts.ExistsPeriodic
import AbcConjecture.NumberFields.HeightInequalities.Lifts.LiftMeet
import AbcConjecture.NumberFields.HeightInequalities.Lifts.CutOfLiftedReadings
import AbcConjecture.NumberFields.HeightInequalities.Lifts.IterationRoundZero
import AbcConjecture.NumberFields.HeightInequalities.Lifts.IterationRoundSucc
import AbcConjecture.NumberFields.HeightInequalities.Lifts.SmallLiftsOfRounds
import AbcConjecture.NumberFields.Effective.LinearLifts.HalfDistance
import AbcConjecture.NumberFields.Effective.LinearLifts.TestCurve
import AbcConjecture.NumberFields.Effective.LinearLifts.NormDefect
import AbcConjecture.NumberFields.Effective.LinearLifts.TwoNodes
import AbcConjecture.NumberFields.Effective.LinearLifts.LineLabels
import AbcConjecture.NumberFields.Effective.LinearLifts.ConsecutiveJets
import AbcConjecture.NumberFields.Effective.LinearLifts.PairSum
import AbcConjecture.NumberFields.Effective.LinearLifts.CurveNearLines
import AbcConjecture.NumberFields.Effective.LinearLifts.SlopeBound
import AbcConjecture.NumberFields.Effective.LinearLifts.IntervalPrimeBounds
import AbcConjecture.NumberFields.Effective.LinearLifts.HalvedLabels
import AbcConjecture.NumberFields.Effective.LinearLifts.ReducedFibre
import AbcConjecture.NumberFields.Effective.LinearLifts.HalvedCurveHeight
import AbcConjecture.NumberFields.Effective.LinearLifts.HalvedFibre
import AbcConjecture.NumberFields.Effective.LinearLifts.Doubling
import AbcConjecture.NumberFields.Effective.LinearLifts.LeastSizes
import AbcConjecture.NumberFields.Effective.LinearLifts.AllSizes
import AbcConjecture.NumberFields.Effective.LinearLifts.LinearExponent

namespace AbcNumberFields.E.LiftsS

open AbcNumberFields.E.LiftsP

theorem allSizes : AllSizes := by
  have hBoxPeel : BoxPeel := boxPeel
  have hFresh : ExistsFresh := existsFresh
  have hDegreeOnePlacePrimes : PrimeNumbers := primeNumbers
  have hScaleProperty : ScaleNumbers := scaleNumbers
  have hPrefixOrder : PrefixOrder := prefixOrder_of prefixBox
  have hAboveCurve : AboveCurve := aboveCurve_of (curveLadder_of hBoxPeel curveJet curvePair) aboveShift
  have hStep : StateStep := stateStep_of existsNodes hDegreeOnePlacePrimes hScaleProperty hAboveCurve
  have hPeriodic : ExistsPeriodic := existsPeriodic_of hDegreeOnePlacePrimes hScaleProperty aboveStart hStep
  have hLiftMeet : LiftMeet := liftMeet_of hDegreeOnePlacePrimes hScaleProperty hFresh (meetNear_of hFresh)
  have hZero : RoundZero := roundZero_of hDegreeOnePlacePrimes hScaleProperty hPeriodic (ladderSource_of hBoxPeel) existsMeetRead hLiftMeet
    meetLeFree leMeet upperSelf
  have hShiftedSumNormUpperBound : ExistsUpper :=
    existsUpper_of cutDatumUpper hPrefixOrder (prefixCutDatum_of prefixBox hPrefixOrder) prefixMeet
  have hSucc : RoundSucc := roundSucc_of hDegreeOnePlacePrimes hScaleProperty (liftCut_of hDegreeOnePlacePrimes hScaleProperty hFresh projectionInBall) hLiftMeet
    existsCutRead cutOrder cutDatumLower hShiftedSumNormUpperBound leShiftTrans (sourceOfRead_of hFresh) existsMeetRead leMeet meetLeMeet
  have hSmall : SmallOfRound := smallOfRound_of hDegreeOnePlacePrimes hScaleProperty sandwich
  exact @allSizes_of hDegreeOnePlacePrimes hZero hSucc hSmall halfDistance testCurve twoNodes lines consecutive slopeBound roomAt
    halvedLabels reducedFibre normDefectOf pairSumOf trackingOf halvedCurveOf halvedFibreOf doublingOf leastSizesOf
    allSizesOf

end AbcNumberFields.E.LiftsS
