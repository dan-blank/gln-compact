import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

noncomputable section
namespace FormsAsCovers.Blur.Zero
open Finset Fintype
open scoped BigOperators

variable {k M σ τ α : Type} [Field k] [AddCommGroup M] [Module k M] [Fintype σ] [Fintype τ]

variable [DecidableEq σ] {W : σ → Finset k} {w x : σ → k}

open Classical in
def lag (W : σ → Finset k) (w x : σ → k) : k := ∏ i, ∏ a ∈ (W i).erase (w i), (w i - a)⁻¹ * (x i - a)

omit [DecidableEq σ] in
@[simp] theorem lagrange_basis_self : lag W w w = 1 := by
  classical exact Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ m => inv_mul_cancel₀ (sub_ne_zero.2 (ne_of_mem_erase m).symm)

end FormsAsCovers.Blur.Zero
