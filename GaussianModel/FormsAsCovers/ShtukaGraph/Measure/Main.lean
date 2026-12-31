import GaussianModel.FormsAsCovers.ShtukaGraph.Measure.JointPlaces
import GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.JointPlaces

namespace FormsAsCovers.Graph
open GaussianFoundations Grand
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (J : Joined L n) {S : Set (Pair n)}

theorem Joined.sized : Sized J.numbers := ⟨J.Q, J.polytope, J.big, J.exists_gauge, J.exists_cheb⟩

end FormsAsCovers.Graph
