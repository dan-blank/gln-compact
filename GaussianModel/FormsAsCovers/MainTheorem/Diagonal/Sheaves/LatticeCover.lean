import GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticeQuotientLimit
import GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticePresentation
import GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.ThickRelations

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open Grand.Limit RamanujanBound RamanujanBound.Axes Filter Topology PartialClassEmbedding Transport Transport.Frame
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {h : (convex P).Convex} (E : Y.Sheaf h) {m t k δ : ℝ}

end FormsAsCovers.Summit.Diagonal
