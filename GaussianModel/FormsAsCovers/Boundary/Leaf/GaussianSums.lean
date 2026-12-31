import GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.UnitOrderRankOne
import GaussianModel.FormsAsCovers.ShtukaGraph.Bands.PositiveThetaProfile

noncomputable section

namespace FormsAsCovers.Boundary.Leaf

open Real Set Filter Topology
open Grand (Euc)
open FormsAsCovers.Infinity (Atom)
open FormsAsCovers.Graph.GraphBandOrders (theta seed profile node)

variable {x X D : ℝ}

def jacobi (x : ℝ) : ℝ := ∑' t : Atom 1, exp (-π * (x * ‖(t 0 : ℂ)‖ ^ 2))

def bell (X D : ℝ) : ℝ := X⁻¹ * jacobi (D / X)

def mass (Q A S : ℝ) : ℝ := bell (1 + 4⁻¹ * S) (A + 4⁻¹ * Q) + 4 * bell (1 + 4 * S) (A + 4 * Q) - 5 * bell (1 + S) (A + Q)

end FormsAsCovers.Boundary.Leaf
