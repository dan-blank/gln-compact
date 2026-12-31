import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc Fam)
variable {n K : Type} [Fintype n] [DecidableEq n] [NormedField K] [IsUltrametricDist K]
@[reducible] def wbR : NormedRing (Matrix n n K) where
  toRing := instRing
  toNorm := Matrix.normedAddCommGroup.toNorm
  toMetricSpace := Matrix.normedAddCommGroup.toMetricSpace
  dist_eq := Matrix.normedAddCommGroup.dist_eq
  norm_mul_le := norm_mul_le (α := SenTheoryCharts.Mx n K)
attribute [local instance] wbR
theorem wbU : IsUltrametricDist (Matrix n n K) := (inferInstance : IsUltrametricDist (SenTheoryCharts.Mx n K))
@[reducible] def wbA {k : Type} [NormedField k] [NormedAlgebra k K] : NormedAlgebra k (Matrix n n K) where
  toAlgebra := instAlgebra
  norm_smul_le := norm_smul_le (β := SenTheoryCharts.Mx n K)
attribute [local instance] wbU wbA
abbrev matrixToEndAlgHom (K : Type) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K →ₐ[K] End K (Fin n → K) := toLinAlgEquiv'.toAlgHom
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {𝓦 : Set (Subgroup Z.E)} {Θ : Fam p Z.E}
variable (sw : IsInertiaFamily 𝓦 Θ)
include sw
end ProPGrothendieck.SO.F
