import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PlaneStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FrattiniTrivialStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.Matrix
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.DensityBound

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open ProPGrothendieck.SO.F (continuous_log_and_tendsto_difference_quotient log_form_isForm lg_add_smul_of_form log_zero_form formSubmodule)
open ProPGrothendieck.SO.C (exists_surface_generators_dual_basis)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {k : MulAut Y.Q} {v w : Y.Q → ℂ_[p]}
theorem exists_finiteDimensional_values (o : IsOpen (U : Set Y.Q)) (a : IsZeroExtendedHom U v) : ∃ S : Submodule ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] S ∧ ∀ y, v y ∈ S := by
  obtain ⟨h, x, l, -, b⟩ := exists_surface_generators_dual_basis Y o
  refine ⟨Submodule.span ℚ_[p] (Set.range fun i => v (x i)), FiniteDimensional.span_of_finite _ (Set.finite_range _), fun y => ?_⟩
  rw [b.2 v a y]
  refine Submodule.sum_mem _ fun i _ => ?_
  have e : zC p (l i y) * v ((Subtype.val ∘ x) i) = ((l i y : ℤ_[p]) : ℚ_[p]) • v (x i) := by
    rw [Algebra.smul_def]
    rfl
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end ProPGrothendieck.SO.A
