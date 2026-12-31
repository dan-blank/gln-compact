module

public import AbcConjecture.Foundations.Heights.LiftSum.OneIndex
import AbcConjecture.Foundations.Heights.LiftSum.Tiling

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.LiftSum

abbrev lamOf (b : ℕ) (J : ℝ) : ℕ := ⌈Real.log J ^ b⌉₊

variable {b : ℕ} {J : ℝ}

theorem le_lamOf : Real.log J ^ b ≤ lamOf b J := Nat.le_ceil _

end AbcFoundations.Heights.LiftSum
