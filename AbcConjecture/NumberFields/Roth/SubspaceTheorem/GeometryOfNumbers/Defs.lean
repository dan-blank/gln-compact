module
public import AbcConjecture.NumberFields.Roth.SubspaceTheorem.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.RothSubspaceTheorem.Subspace
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

structure Sys (K : Type) [Field K] [NumberField K] (n : ℕ) where
  T : Finset (FinitePlace K)
  inf : InfinitePlace K → Matrix (Fin n) (Fin n) K
  fin : FinitePlace K → Matrix (Fin n) (Fin n) K

end AbcNumberFields.RothSubspaceTheorem.Subspace
