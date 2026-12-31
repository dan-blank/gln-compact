module
public import Mathlib

@[expose] public section

noncomputable section
namespace AbcNumberFields.RothSubspaceTheorem.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infinitePlaceSupNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

end AbcNumberFields.RothSubspaceTheorem.Subspace
