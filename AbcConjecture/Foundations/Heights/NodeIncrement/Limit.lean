module

public import AbcConjecture.Foundations.Heights.Transfer.FiberBounds
public import AbcConjecture.Foundations.Places.FiltrationHeights
import AbcConjecture.Foundations.Heights.Transfer.TameClasses

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.NodeGain
variable {R : Regime} {S : Setup R}

def nodes (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntVariableSeq} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.FibData Z α γ w (k + 1) (nodes k) a)

variable {x : S.X} {y : ℕ → S.A.M.F}

end AbcFoundations.Heights.NodeGain
