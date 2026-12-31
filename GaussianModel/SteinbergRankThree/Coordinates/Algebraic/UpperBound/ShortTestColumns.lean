import GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Main
import GaussianModel.SteinbergRankThree.Adic.Lattice.BlockMatrices
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.SquareMatricesCost
import GaussianModel.SteinbergRankThree.Adic.Douglas

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta.Upper
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField Half Lam MulOpposite Matrix Many.Length
open Fintype (card)
open scoped Kronecker

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {α β B : Type} [Finite α] [Finite β] {S : Set Site} {t : ℝ}

variable {σ : Scale} [AdicField σ K] {ι : σ → Type} [∀ i, Fintype (ι i)]

def row [DecidableEq B] (q : B → ∀ i, Matrix (ι i) (ι i) Cl) (γ : B) (i : σ) : Matrix (B × ι i) (B × ι i) Cl :=
  .of fun u v => if γ = u.1 then q v.1 i u.2 v.2 else 0

variable [Fintype B] [DecidableEq B]

end SteinbergRankThree.Coordinates.Theta.Upper
