import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.FormValues
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GraphOfGroups

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V ProPGrothendieck.SO.U ProPGrothendieck.SO.C MulAction Multiplicative Subgroup
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {G B : Type} [Group G] [TopologicalSpace G] [Group B] [TopologicalSpace B]
theorem multiplicative_padicInt_eq_one_of_pow {t : Multiplicative ℤ_[p]} {n : ℕ} (o : n ≠ 0) (h : t ^ n = 1) : t = 1 := (smul_eq_zero.1 (show n • t.toAdd = 0 from h)).resolve_left o
variable [CompactSpace G]
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
omit [CompactSpace G] in
theorem surfaceGroup_eq_one_of_pow_eq_one {z : Y.Q} {n : ℕ} (o : n ≠ 0) (h : z ^ n = 1) : z = 1 := by_contra fun m => by
  obtain ⟨e, -, rfl, -, i⟩ := (AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.2.1 z
  exact m (by rw [multiplicative_padicInt_eq_one_of_pow o (i m ((map_pow ..).trans (h.trans (map_one e).symm))), map_one])
variable [MeasureValuedCocycles.Pf B] {j : Y.Q →* B} (c : Continuous j) (i : Function.Injective j) (o : IsOpen (j.range : Set B))
include c i
include o
end ProPGrothendieck.SO.D
