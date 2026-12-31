import GaussianModel.FiniteCovers.Statement.UnramifiedPrimes
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction

noncomputable section
namespace FiniteCoverTheory.Forms.AllPrimesCuspForms
open MulAction Finset Matrix Projectivization
open scoped Classical LinearAlgebra.Projectivization

local notation "𝐏" => ℙ ℂ (Fin 2 → ℂ)
variable {A : GL (Fin 2) ℂ} {α β : ℂ} {x y : Fin 2 → ℂ}

theorem trace_pow {A : Matrix (Fin 2) (Fin 2) ℂ} (t : A.trace = α + β) (d : A.det = α * β) : ∀ k : ℕ, (A ^ k).trace = α ^ k + β ^ k
  | 0 => by norm_num
  | 1 => by simpa
  | k + 2 => by
    have e (B : Matrix (Fin 2) (Fin 2) ℂ) : (B * A * A).trace = A.trace * (B * A).trace - A.det * B.trace := by simp [Matrix.mul_apply, trace_fin_two, det_fin_two]; ring
    rw [pow_succ A, pow_succ A, e, ← pow_succ, trace_pow t d k, trace_pow t d (k + 1), t, d]; ring

variable {G : Type} [Group G] [Finite G] {ρ : G →* GL (Fin 2) ℂ}

end FiniteCoverTheory.Forms.AllPrimesCuspForms
