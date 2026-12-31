import Mathlib

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open Matrix Module

variable {K : Type} [Field K]

theorem trace_basis {ι : Type} [Fintype ι] [DecidableEq ι] {e : ℕ}
    (b : Basis ι K (Fin e → K)) (f : (Fin e → K) →ₗ[K] (Fin e → K)) (l : ι → K)
    (h : ∀ j, b.repr (f (b j)) j = l j) : LinearMap.trace K _ f = ∑ j, l j := by
  rw [LinearMap.trace_eq_matrix_trace K b f, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h]

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
