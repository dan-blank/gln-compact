import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Parts.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.PointClass
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.SimpleZeros
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.RelationsForceDependence
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.JetsAndDerivations

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Submodule
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {n : ℕ} {l : Fin n → Y.Q → ℂ_[p]} {g G : Fin n → X.Ω} {x x' a : Fin n → Qb p}
def pointHyperplane (x : Fin n → Qb p) : Set (Fin n → ℂ_[p]) := {b | ∑ i, b i * x i = 0}
theorem pointHyperplane_eq_of_proportional {c : Qb p} (h : ∀ i, x i = c * x' i) (o : x ≠ 0) : pointHyperplane x = pointHyperplane x' := Set.ext fun b => by
  have : c ≠ 0 := fun e => o (funext fun i => by simp [h, e])
  simp [pointHyperplane, h, PadicComplex.coe_eq, mul_left_comm _ (algebraMap _ ℂ_[p] c), ← Finset.mul_sum, this]
end ProPGrothendieck.HyperbolicCurves
