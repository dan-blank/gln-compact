module
public import Mathlib

@[expose] public section

noncomputable section
namespace AbcNumberFields.RothSubspaceTheorem.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infinitePlaceSupNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def Frames {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (fI w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (fF v i)

end AbcNumberFields.RothSubspaceTheorem.Subspace
