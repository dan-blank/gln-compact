import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.UltralimitField
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.AmalgamationUnitBall
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.AmalgamationQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Amalgamation
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.PointTransfer
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Stability
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Compactness
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Locality
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.GaussNorm
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Splitting
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Gluing
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.AffinoidCovering
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.MaximumPrinciple
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Nonvanishing
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.LowerBound
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Division
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.IdentityTheorem
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.BoundedConstant
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.RationalOnLine
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Trace
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ConjugateHomomorphisms
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.PrimitiveElement
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.CoefficientDescent
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Rationality
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.MeromorphicExample

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
open scoped IntermediateField
theorem a_head : ValuationRingsMaximalIdealSurvives ∧ RankOnePartOfValuation ∧ UltrametricFieldAmalgamation ∧ OutsideClosureIsMoved ∧ ST ∧ DiscCoverCompactness ∧ BoundedFunctionLocality ∧ BoundedTupleLocality ∧ GaussNormOnDisc ∧ PolePartSplitting ∧ ApproximationGlues ∧ GluingOverCover ∧ DiscDomainNormalFormMaximumPrinciple ∧ NonzeroAnalyticApproximation ∧ PolynomialLowerBound ∧ AnalyticDifferenceQuotient ∧ ApproximablePairStatement ∧ ApproximableIsRational ∧ MeromorphicOnLineIsRational ∧ SumsOverFibre ∧ LimitPlacesConjugate ∧ SubspaceFamilyIsAlgebraic ∧ LineThroughOneTExample := by
  have am := am_holds valuationRingsMaximalIdealSurvives_holds rankOnePartOfValuation_holds
  have mv := mv_holds am
  have st := st_holds ProPGrothendieck.SeriesGrowthTranscendence.standardPartFieldExists_holds
  have cpt := cpt_holds am st
  have gv := gaussNormOnDisc_holds
  have spl := spl_holds gv
  have gluing₂ := approximationGlues_of_gaussNormOnDisc gv spl
  have cov := cov_holds gv
  have loc := loc_holds mv cpt gluing₂ cov
  have nb := tuple_locality_of_discCoverCompactness cpt
  have mx := maximum_principle_of_gaussNormOnDisc gv spl
  have nz := nz_holds gv mx
  have lb := lb_holds gv mx nz
  have dv := div_holds gv mx
  have i := id_holds mx lb dv
  have rl := rational_on_line_of_gaussNormOnDisc gv gluing₂ cov mx i approximableIsRational_holds
  have trc := sumsOverFibre_of_locality loc nb
  have cj := limitPlacesConjugate_of_maximum_principle mx
  exact ⟨valuationRingsMaximalIdealSurvives_holds, rankOnePartOfValuation_holds, am, mv, st, cpt, loc, nb, gv, spl, gluing₂, cov, mx, nz, lb, dv, i, approximableIsRational_holds, rl, trc, cj,
    rat_of valuesAtPlaces_holds (prm_of_plc valuesAtPlaces_holds) (coordinatesOverSmallField_of_valuesAtPlaces valuesAtPlaces_holds) cj trc rl, lineThroughOneTExample_of_valuesAtPlaces valuesAtPlaces_holds⟩
theorem rat_holds : SubspaceFamilyIsAlgebraic := a_head.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
end ProPGrothendieck.SurfaceActionLimitTower.A
