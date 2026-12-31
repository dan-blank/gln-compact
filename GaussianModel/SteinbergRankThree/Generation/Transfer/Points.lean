import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Boxes
import GaussianModel.SteinbergRankThree.Generation.LeafTests
import GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Defs
import GaussianModel.SteinbergRankThree.Generation.Transfer.Defs
import GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Splitting
import GaussianModel.SteinbergRankThree.Generation.Transfer.TestChoice.Grids
import GaussianModel.SteinbergRankThree.Surface.Copies
import GaussianModel.SteinbergRankThree.Surface.Extension.Basic
import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame
import GaussianModel.SteinbergRankThree.Lamination.FrameRank.FundamentalDomain

namespace SteinbergRankThree.CoordinateGeneration
open GaussianFoundations Lin.Sub Maass RankTwoForms Half Lam Filter Topology Function

variable [Datum] {σ : Scale}

local instance locallyFree_self : LocallyFree 𝔾 𝔾 := ⟨.of_forall fun _ _ => mul_eq_right.1⟩

variable (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {t : Fin m → Trial} {s v w : ℝ} {x : Point} {A B : Profile 𝔾}

end SteinbergRankThree.CoordinateGeneration
