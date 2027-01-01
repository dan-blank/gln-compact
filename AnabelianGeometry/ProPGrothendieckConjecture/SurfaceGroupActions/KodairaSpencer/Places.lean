import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FunctionWithOnePole
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacyCriterion
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.PoleCount
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.SeparatingElement

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Polynomial
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {L : IntermediateField (Qb p) X.Ω} {V : X.ValuationRings}
theorem exists_gn_of_fg_of_ne_bot (fg : L.FG) (nb : L ≠ ⊥) : ∃ n, IsFunctionFieldOfGenus (Qb p) L n := by
  obtain ⟨x, x1, x2⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 nb)
  have xt : Transcendental (Qb p) x := fun a => x2 (mem_bot.2 (isAlgebraic_Qb_iff_mem_Cs.1 a))
  have t : Transcendental (Qb p) (⟨x, x1⟩ : L) := fun h => xt (IntermediateField.isAlgebraic_iff.1 h)
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem X.dim L x1 xt).1 _ (mem_adjoin_simple_self _ _) t).2
  have := essFiniteType_iff.2 fg
  have : Algebra.EssFiniteType (Qb p)⟮(⟨x, x1⟩ : L)⟯ L := .of_comp (Qb p) _ _
  have : Module.Finite (Qb p)⟮(⟨x, x1⟩ : L)⟯ L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact SurfaceActionLimitTower.C.exists_gn_of_finrank_ne_zero t Module.finrank_pos.ne'
end
end ProPGrothendieck.SurfaceActionWeightCriterion
