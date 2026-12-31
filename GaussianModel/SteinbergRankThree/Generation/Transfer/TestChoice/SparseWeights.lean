import GaussianModel.SteinbergRankThree.Generation.Transfer.Defs
import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open Maass Half Lam Filter Function Set
open scoped NNReal

variable [Datum] {S S' : Set Gt} {x : Point} {g g' : G} {y z : Hs} {𝕜 : Coef}

def nefTwistDegreeCost : ℕ := nef_points.choose + graphCostWidth

def gapSpread : ℝ≥0 := nef_points.choose_spec.choose ⊔ graphSpread

end SteinbergRankThree.CoordinateGeneration
