import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.AutomorphismLifting
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.GroupAction

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical
theorem isAlgebraic_of_mem_algebraicClosure {F K : Type} (M : Type) [Field F] [Field K] [Field M] [Algebra F K] [Algebra M K] [Algebra.IsAlgebraic M K]
    (h : ∀ m, algebraMap M K m ∈ algebraicClosure F K) : Algebra.IsAlgebraic F K := by
  have : Algebra.IsAlgebraic (algebraicClosure F K) K := ⟨fun z => ((Algebra.IsIntegral.isIntegral (R := M) z).map_of_comp_eq
    ((algebraMap M K).codRestrict (algebraicClosure F K) h) (RingHom.id K) (RingHom.ext fun _ => rfl)).isAlgebraic⟩
  exact Algebra.IsAlgebraic.trans F (algebraicClosure F K) K
end ProPGrothendieck.SurfaceActionWeightCriterion
