import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FreeActionCyclic
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.ReductionContinuity
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspDistributions.TorsionCuspInfiniteOrder
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.CosetSpaces

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem heisenberg_relator_eq {n g : ℕ} (α β : Fin g → kap_Heis n) : rel α β = ⟨0, 0, ∑ i, ((α i).a * (β i).b - (β i).a * (α i).b)⟩ := by
  unfold rel
  induction g with
  | zero => rfl
  | succ g h =>
    rw [List.ofFn_succ, List.prod_cons, h, Fin.sum_univ_succ]
    simp only [kap_t_heis_mul, kap_t_heis_inv]
    ext <;> dsimp only <;> ring
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} {a b : Fin g → Q}
end ProPGrothendieck.SurfaceGroupOuterActions.K
