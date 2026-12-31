import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NoncommRing

noncomputable section
namespace SteinbergRankThree.Casimir
open Finset Matrix Module

variable {K α : Type} [Field K] [Fintype α] [DecidableEq α] {E : Fin 3 → Fin 3 → Matrix α α K} {w : α → Fin 3 → ℕ}

structure IsRep (E : Fin 3 → Fin 3 → Matrix α α K) (w : α → Fin 3 → ℕ) : Prop where
  rel (a b c d) : E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - if a = d then E c b else 0
  diag (a) : E a a = diagonal fun e => (w e a : K)

def cas (E : Fin 3 → Fin 3 → Matrix α α K) := ∑ a, ∑ b, E a b * E b a

namespace IsRep
variable (h : IsRep E w)
include h

theorem map {L : Type} [Field L] (f : K →+* L) : IsRep (fun a b => f.mapMatrix (E a b)) w where
  rel a b c d := by simpa only [map_sub, map_mul, apply_ite f.mapMatrix, map_zero] using congrArg f.mapMatrix (h.rel a b c d)
  diag a := by simp [h.diag]

theorem diag_apply (a v e) : (E a a *ᵥ v) e = w e a * v e := by rw [h.diag, mulVec_diagonal]

variable [CharZero K]

variable {U : Submodule K (α → K)} (s : ∀ a b, ∀ v ∈ U, E a b *ᵥ v ∈ U)
include s

omit s

end IsRep
end SteinbergRankThree.Casimir
