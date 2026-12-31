import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.OpenSubgroupsSurfaceGroups
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.UnipotentMatrices
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.RingFiltration
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.InnerDerivations

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace MvPowerSeries
variable {p : ℕ} [Fact p.Prime]
theorem coeff_mul_single_one_and_two {σ : Type} (i : σ) (a b : PS p σ) : (a * b) (.single i 1) = a 0 * b (.single i 1) + a (.single i 1) * b 0 ∧
    (a * b) (.single i 2) = a 0 * b (.single i 2) + a (.single i 1) * b (.single i 1) + a (.single i 2) * b 0 := by
  classical
  constructor
  · show coeff _ (a * b) = _
    rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
    simp [coeff_apply]
  · show coeff _ (a * b) = _
    rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp [coeff_apply, add_assoc]
variable {X : Fr p} {V : Subgroup X.Q}
variable {f a b a' b' : X.F}
variable {T : X.F →ₗ[ℂ_[p]] X.F}
end ProPGrothendieck.SurfaceGroupOuterActions.C
