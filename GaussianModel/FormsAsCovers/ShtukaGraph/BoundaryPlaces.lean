import GaussianModel.FormsAsCovers.ShtukaGraph.Main
import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.ModeratePlaces

namespace FormsAsCovers.Graph
open GaussianFoundations Grand NumberField
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))]

variable (n) in
def whole : Set (Pair n) := {p ∈ tropical n | Boundary.Bars.Whole p.chain}

end FormsAsCovers.Graph
