import GaussianModel.SteinbergRankThree.Generation.Defs
import GaussianModel.SteinbergRankThree.Generation.Nakayama.LocalSolution
import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Defs

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open Maass Half Lam Filter
open scoped NNReal

variable [Datum]

structure Trial extends Plot where
  move : U → G
  V : Set Gt
  isOpen : IsOpen V
  bounded : IsCompact (closure V)
  sparse : Sparse graphSpread V
  wide : graphCostWidth < width
  profile : Profile 𝔾
  profile_le (v : Gt) : profile v ≤ V.indicator 1 v

abbrev Trial.test (t : Trial) (r : ℝ) : Test 𝔾 := ⟨t.U, fun u => G.toGt (t.move u), r * (t.width + 1), t.profile⟩

end SteinbergRankThree.CoordinateGeneration
