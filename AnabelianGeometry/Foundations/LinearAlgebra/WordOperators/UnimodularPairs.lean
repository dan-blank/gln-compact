import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace UnimodularBezout

theorem pick {R : Type} [CommRing R] (c0 c1 s0 s1 z : R)
    (hc : ∃ x0 x1, c0 * x1 - c1 * x0 = 1) (hs : ∃ t0 t1, s0 * t0 + s1 * t1 = 1) :
    ∃ M : Matrix (Fin 2) (Fin 2) R, M.det = 1 ∧
      s0 * (M 0 0 * c0 + M 0 1 * c1) + s1 * (M 1 0 * c0 + M 1 1 * c1) = z := by
  obtain ⟨x0, x1, hx⟩ := hc
  obtain ⟨t0, t1, ht⟩ := hs
  refine ⟨!![(z * t0 - s1) * x1 + t0 * c1, -((z * t0 - s1) * x0) - t0 * c0;
    (z * t1 + s0) * x1 + t1 * c1, -((z * t1 + s0) * x0) - t1 * c0], ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination (c0 * x1 - c1 * x0) * ht + hx
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination z * (c0 * x1 - c1 * x0) * ht + z * hx

end UnimodularBezout
end G
end PadicSections
