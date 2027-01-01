import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.BlockMatching
import GaussianModel.FormsAsCovers.Sheaf.ZeroEstimate.GenericPoints
import GaussianModel.FormsAsCovers.Sheaf.ZeroEstimate.EntropyIncrement

noncomputable section

namespace FormsAsCovers.Sheaf.Pigeon

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter
open scoped Pointwise

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {e l b b' : ℕ} {μ δ : ℝ} {N : Set F} {x y : F}

variable (r : Ray K F e μ δ)

variable (p : 0 ≤ δ)

def site : ℕ → GaussianFoundations.Site ↪ GaussianFoundations.Site
  | 0 => GaussianFoundations.TestsBoundedBy.even
  | b + 1 => (site b).trans GaussianFoundations.TestsBoundedBy.odd

def power (N : Set F) (k : ℕ) : Set F := ((List.range k).map fun b => move (site b) '' N).prod

end FormsAsCovers.Sheaf.Pigeon
