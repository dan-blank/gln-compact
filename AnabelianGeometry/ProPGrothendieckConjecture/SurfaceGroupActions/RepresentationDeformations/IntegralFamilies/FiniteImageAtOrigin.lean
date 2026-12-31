import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.StableLattice
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.OpenSubgroupsSurfaceGroups
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.UnipotentMatrices
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.LinearUniqueness

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {σ n : Type} [Fintype n] [DecidableEq n] {Y : Fr p} (T : Y.F →ₗ[ℂ_[p]] Y.F)
omit [DecidableEq n] in
theorem in_co (A B : Matrix n n ℂ_[p]) (t : σ → ℂ_[p]) (D : Matrix n n (PS p σ)) (k l) (I : σ →₀ ℕ) :
    (A.map C * D.map (rescale t) * B.map C : Matrix n n (PS p σ)) k l I = ∑ j, ∑ i, (A k i * B j l * I.prod fun s m => t s ^ m) * D i j I := by
  show coeff I ((A.map C * D.map (rescale t) * B.map C : Matrix n n (PS p σ)) k l) = ∑ j, ∑ i, _ * coeff I (D i j)
  simp only [mul_apply, map_apply, map_sum, coeff_mul_C, coeff_C_mul, coeff_rescale, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
end ProPGrothendieck.SurfaceGroupOuterActions.M
