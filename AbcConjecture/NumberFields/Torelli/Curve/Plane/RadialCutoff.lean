import AbcConjecture.NumberFields.Torelli.Curve.Plane.PolarCoordinates

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r : ℂ}

theorem Plane_circle_sym (t : ℝ) (F : ℂ → ℂ) :
    (∮ z in C(c, t), F z) = ∫ θ in (-π)..π, circleMap 0 t θ * I * F (circleMap c t θ) := by
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
  have hp : Function.Periodic (fun θ => circleMap 0 t θ * I * F (circleMap c t θ)) (2 * π) := fun θ => by
    simp only [periodic_circleMap _ _ θ]
  have := hp.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at this
  exact this

end AbcNumberFields.Torelli
