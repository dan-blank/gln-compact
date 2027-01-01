import Mathlib

open Polynomial Matrix
noncomputable section
namespace MumfordTateTateForms.GP
variable {p : ℕ} [Fact p.Prime]
abbrev M2 (S : Type) := Matrix (Fin 2) (Fin 2) S

def Two (l : ℚ_[p]) (T : M2 ℚ_[p]) : Prop :=
  2 ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (insert l (Set.range (Function.uncurry T))))
end MumfordTateTateForms.GP
