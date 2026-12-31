import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SurfaceModel
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Homomorphisms

namespace FormsAsCovers.Summit.Total
open Grand GaussianFoundations GaussianFoundations.Laurent NumberField
open GaussianFoundations.Laurent.OpHom (ofFEmb)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [Subsingleton (InfinitePlace (Fld n))] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)}
  {S : Surface L n} {T : Core 𝓖 𝓗 S} (full : T.IsFull)

theorem Core.IsFull.surjective_square (h : Cover.ClassField.Receives n S.F) : Function.Surjective (ofFEmb (full.source.𝓚.emb none)) := fun x =>
  (GaussianFoundations.Laurent.range_graph_iff _).1 ((full.range_eq h x.graph).imp fun _ => .intro trivial)

end FormsAsCovers.Summit.Total
