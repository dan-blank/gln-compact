import AbcConjecture.NumberFields.RelativeDiscriminant.Assembly
import AbcConjecture.NumberFields.RelativeDiscriminant.CalculusAtEmbedding
import AbcConjecture.NumberFields.RelativeDiscriminant.PolynomialConstants
import AbcConjecture.NumberFields.RelativeDiscriminant.RescaledProductFormula
import AbcConjecture.NumberFields.RelativeDiscriminant.StagesPowerRatio
import AbcConjecture.NumberFields.RelativeDiscriminant.OnePlaceProductFormula
import AbcConjecture.NumberFields.RelativeDiscriminant.StageDeductions
import AbcConjecture.NumberFields.RelativeDiscriminant.CoverProductFormula
import AbcConjecture.NumberFields.RelativeDiscriminant.MonomialProductFormula
import AbcConjecture.NumberFields.RelativeDiscriminant.ChartChoice
import AbcConjecture.NumberFields.RelativeDiscriminant.ChartModel
import AbcConjecture.NumberFields.RelativeDiscriminant.TorusChartEstimate
import AbcConjecture.NumberFields.HeightInequalities.Relative.ArcRoots
import AbcConjecture.NumberFields.HeightInequalities.Relative.PlacesOver
import AbcConjecture.NumberFields.RelativeDiscriminant.EtaleFormalArc
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.NumberTheory.Height.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import AbcConjecture.NumberFields.RelativeDiscriminant.StateSystem.Defs
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.SlopeBoundStatements
import AbcConjecture.NumberFields.AlgebraicPoints.PairStatements
import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.RelativeLift
import AbcConjecture.NumberFields.HeightInequalities.Towers.Descent.DescentRatios
import AbcConjecture.NumberFields.HeightInequalities.Towers.Descent.TangentQuotients
import AbcConjecture.NumberFields.HeightInequalities.Towers.Descent.TowerNumbers
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.NoetherNormalisation
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.EffectiveNullstellensatz
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.RankConditions
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.RelationDegree
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.SmallSolutionOfRank
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.GenericTransfer
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.GenericWitness
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.IntegralDegree
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems
import AbcConjecture.NumberFields.Vojta.Bertini.DualDerivations
import AbcConjecture.NumberFields.Vojta.Bertini.DerivationExtensionality
import AbcConjecture.NumberFields.Vojta.Bertini.DiscreteValuation
import AbcConjecture.NumberFields.Vojta.Bertini.Normalisation
import AbcConjecture.NumberFields.Vojta.Bertini.ValuationRings
import AbcConjecture.NumberFields.Vojta.Bertini.DiscretePole
import AbcConjecture.NumberFields.Vojta.Effective.Polynomials.MinimalPolynomialDegree
import AbcConjecture.NumberFields.Vojta.TripleExponential.Main
import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.GrowthFunctions
import AbcConjecture.NumberFields.Vojta.TripleExponential.RationalPoints
import AbcConjecture.NumberFields.Vojta.GaussMap.PlacesBound
import AbcConjecture.NumberFields.Vojta.SharpDiscriminant.FrameInequality.RankOneDeterminant
import AbcConjecture.NumberFields.Vojta.SmallRelationDescent.FrameSumBound

namespace AbcNumberFields.Points
open AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.Extra AbcNumberFields.Extra.Towers AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta

structure FrameStages : Prop where
  traces : TraceWitnessOf
  sheet : ComponentAtPointOf
  fields : NormalFieldsOf
  next : NextLocusOf
  isolated : IsolatedHeightOf
  initial : InitialLocus
  step : DescentStepOf
  violator : TorusViolatorOf
  gain : GainOfFramesOf
  torus : IntoTorus
  frames : FramesOf

open Relative in
theorem torusInequality_level_nine (a : ℕ) : Relative.TorusInequality a (level a 9) :=
  torusInequalityOf_of_charts scaleLossLaws polyDominatingIterateLaws₂ (chartChoiceOf (uniformiserOf idealCovering) (archimedeanScaleOf balancedElement))
    (TorusTowers.chartSectionsOf Cover.spanLaws TorusTowers.pivotColumns torusAuxiliary genericSlides tensorSection) a _ _
    (step_level (i := 7) polyDominatingIterateLaws₂)
    (chartModelOf boundedLaws polyDominatingIterateLaws₂ a _ _ (step_level (i := 4) polyDominatingIterateLaws₂)
      (modelAtPoint_of (Fibre.fibreStages polyDominatingIterateLaws₂) a EffSharp.Adjunction.relativeLift FrameModel.freeCoordinates
        FrameModel.coverSpecialises _ fun _ => le_rfl))
    (monomialFormula_of_stages
    ⟨calcPowerOf, fieldLeaves, widePowerOf, stagesPowerOf, masterPowerOf, Parts.rationalPowerOf, coverPowerOf,
      monomialFormulaOf⟩ a _ fun _ => le_rfl)

theorem nullstellensatz : Chevalley.Nullstellensatz :=
  Chevalley.nullstellensatzOf Chevalley.linearNormalisation Chevalley.relationDegree

theorem framesTower_of (t : FrameStages) : FramesTower :=
  have s := Fibre.fibreStages polyDominatingIterateLaws₂
  have rank := Chevalley.rankConditionsOf nullstellensatz
  t.frames scaleLossLaws polyDominatingIterateLaws₂ Slow.frameSumLe s.height Towers.Descent.tangentQuotients (t.gain Sharp.End.rankOneDet)
    t.torus towerNumbers fun a =>
    have systems := systemsOf a _ _ (step_level (i := 0) (j := 4) polyDominatingIterateLaws₂)
    have fair := (step_level (a := a) (i := 9) (j := 10) polyDominatingIterateLaws₂).1
    t.violator scaleLossLaws t.initial Towers.Descent.descentRatios a (level a 9) fair
      (t.step scaleLossLaws a _ fair
        (t.fields scaleLossLaws (Chevalley.transferOf rank) (Normal.Chevalley.smallSolutionOf_rankConditions rank)
          (t.traces (CurveHeights.balancedDenominatorOfElement balancedElement)) a _ _ (step_level (i := 4) polyDominatingIterateLaws₂)
          (t.sheet EffSharp.Adjunction.relativeLift a _ _ (step_level (i := 3) polyDominatingIterateLaws₂) (leaf_level s a s.height 2)
            (etaleParameters_of s a 1) (generator_of s a) (leaf_level s a s.inverse 2)
            (s.factor a _ _ (step_level (i := 1) polyDominatingIterateLaws₂) (leaf_level s a s.root 0) (leaf_level s a s.height 0)))
          (genericWitnessOf (Bertini.logPlaceOf Bertini.dualDerivations Bertini.logDerivIntegral Bertini.normalisation
            Bertini.discretePole) Bertini.dualDerivations Bertini.derivationExt a _ _ (step_level (i := 1) polyDominatingIterateLaws₂)
            (integralDegreeOf Chevalley.linearNormalisation Size.minpolyDegree a _ _ (step_level (i := 0) polyDominatingIterateLaws₂)))
          systems.1 systems.2)
        (torusInequality_level_nine a) (t.next EffectiveHeightInequalities.Descent.cut a _ _ (step_level (i := 0) polyDominatingIterateLaws₂)))
      (t.isolated a _ _ (step_level (i := 2) polyDominatingIterateLaws₂) (leaf_level s a s.root 1) (etaleParameters_of s a 0))

end AbcNumberFields.Points
