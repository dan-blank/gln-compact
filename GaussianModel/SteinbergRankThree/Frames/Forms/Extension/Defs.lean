import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Defs

noncomputable section

namespace SteinbergRankThree.Lam.Extension

open Maass Half Filter
open scoped NNReal

variable [Datum] {σ : Scale} {ι : Type}

structure Distant (S : Set (GL (Fin 3) ℚ_[ℓ])) : Prop where
  pairwise : S.Pairwise fun γ δ => ∀ z, graphSpread ≤ spread (γ • z) (δ • z)
  gap_eq : ∀ γ ∈ S, ∀ z, gap (γ • z) z = 1

variable [Fintype ι] [DecidableEq ι]

end SteinbergRankThree.Lam.Extension
