import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {X : Fr p}

theorem action_inv_apply_action₃ (e : X.E) (q : X.Q) : X.κ e⁻¹ (X.κ e q) = q := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

end ProPGrothendieck.SurfaceGroupOuterActions.C
