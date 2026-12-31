import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Classes.ClassesOfPoint
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Visibility.PairOrbits

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.W80.V
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem.W72 AbsoluteGrothendieck.CompleteCurveLocalTheorem.W72.Eta AbsoluteGrothendieck.CompleteCurveLocalTheorem.W72.Step AbsoluteGrothendieck.CompleteCurveLocalTheorem.W80.I
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'}

theorem vc_E (s : Step z z') (y : Fin M'.h → z'.G.CC) (j : Fin (M.d + 1)) :
    z'.G.frm (z'.c (s.ι j)) y = z'.G.frm (z.c j) (s.πC y) := by
  simp only [GF.frm, Step.πC, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg z'.G.io (s.hc j (Pi.single i 1))
  simp only [form, map_sum, map_mul, Pi.single_apply, apply_ite (GaussFieldAbelConverse.zc p), map_one, map_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [this, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [← mul_assoc, mul_comm (z'.G.io (z.c j l))]; rfl

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.W80.V
end
