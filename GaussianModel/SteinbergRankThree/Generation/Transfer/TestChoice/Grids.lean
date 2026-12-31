import GaussianModel.SteinbergRankThree.Generation.Transfer.TestChoice.SparseWeights
import GaussianModel.SteinbergRankThree.Generation.GridTests.OneTest
import GaussianModel.SteinbergRankThree.ArithmeticGroup.HoweMoore.Main
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Orbits.HorosphericalGroup
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Orbits.LocalGlobalCubes

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open Maass Half Lam Filter Topology Set
open scoped NNReal MatrixGroups Pointwise

variable [Datum] {K : ℝ≥0}

structure Trial.Good (t : Trial) (r : ℝ) (W : Profile 𝔾 → ℝ → ℝ) : Prop where
  large : (t.test r).IsLarge (range G.toGt) W
  sparse : Sparse gapSpread t.V
  wide : 7 * nefTwistDegreeCost ≤ t.width

end SteinbergRankThree.CoordinateGeneration
