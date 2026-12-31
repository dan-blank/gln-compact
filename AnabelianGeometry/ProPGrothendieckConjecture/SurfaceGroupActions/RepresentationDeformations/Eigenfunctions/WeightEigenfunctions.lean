import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {X : Fr p}

theorem rankOneBaseCp_iota_eq_zC (u : ℤ_[p]) : (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι u = zC p u := rfl

theorem action_inv_apply_action₃ (e : X.E) (q : X.Q) : X.κ e⁻¹ (X.κ e q) = q := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

theorem zC_units_zpow (u : ℤ_[p]ˣ) (k : ℤ) : zC p ((u ^ k : ℤ_[p]ˣ) : ℤ_[p]) = zC p (u : ℤ_[p]) ^ k := by
  have := congrArg Units.val (map_zpow (Units.map (zC p).toMonoidHom) u k)
  rw [Units.val_zpow_eq_zpow_val, Units.coe_map, Units.coe_map] at this
  exact this

theorem zC_character_ne_zero {H : Subgroup (padicInertiaSubgroup p)} (t : H) : zC p (cH t : ℤ_[p]) ≠ 0 :=
  ((cH t).isUnit.map (zC p)).ne_zero

end ProPGrothendieck.SurfaceGroupOuterActions.C
