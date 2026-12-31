import GaussianModel.MaassForms.HardSubspace.Permutations.SudakovFernique
import GaussianModel.Ramanujan.Pigeonhole.Width
noncomputable section
namespace GaussianCohomology.Fields
open MeasureTheory ProbabilityTheory Finset GaussianFoundations RamanujanBound
open Maass.HardSubspace₂.Permutations (gauss)
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]

def sign (b : Bool) : ℝ := if b then 1 else -1

variable (w : Seminorm ℝ (I → ℝ))

variable {σ : Type} [Fintype σ] {n : ℕ}

end GaussianCohomology.Fields
