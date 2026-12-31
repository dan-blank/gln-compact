import Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.Operators
import Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Order
open Matrix Polynomial Filter Finset WeilPolynomialFrames

variable {h : ℕ} {c₀ : ℝ}

namespace Ops
variable {I : Index} {ι κ O Z : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Ring O] [Ring Z]

variable {j : Matrix κ κ ℤ →+* O}

variable {x : Matrix ι ι (Matrix κ κ ℤ)}

variable (κ) in
theorem exists_overring : ∃ (O : Type) (_ : Ring O) (_ : Algebra ℤ_[2] O) (j : Matrix κ κ ℤ →+* O), Function.Injective j ∧
    ∀ (w : Weil h c₀) (F V : Matrix κ κ ℤ), aeval F w.P = 0 → F * V = w.p → IsRoot w (j F) (j V) := by
  obtain ⟨j, inj⟩ : ∃ j : Matrix κ κ ℤ →+* Matrix κ κ ℚ_[2], Function.Injective j :=
    ⟨(Int.castRingHom _).mapMatrix, Matrix.map_injective Int.cast_injective⟩
  refine ⟨_, _, inferInstance, j, inj, fun w F V root e => ?_⟩
  have u : IsUnit (w.p : Matrix κ κ ℚ_[2]) := by
    simpa using (IsUnit.mk0 (w.p : ℚ_[2]) (by exact_mod_cast w.prime.ne_zero)).map (algebraMap ℚ_[2] (Matrix κ κ ℚ_[2]))
  have FV : j F * j V = w.p := by rw [← map_mul, e, map_natCast]
  exact ⟨by rw [← WeilPolynomialFrames.map_aeval, aeval_irrel _ root, map_zero], FV,
    (isUnit_of_mul_isUnit_left (FV ▸ u)).mul_left_cancel (by rw [← mul_assoc, FV, Nat.cast_comm]), u⟩

end Ops

end ShtukaTheory.Abelian.Order
