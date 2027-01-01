import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Defs
import ArtinConjecture.SolubleLayers.BoundaryPoints.Setting
import ArtinConjecture.SolubleLayers.BoundaryPoints.CocycleAlgebra.Values
import ArtinConjecture.SolubleLayers.Lagrangians.Identities
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter Polynomial
open PadicHodge (Qp)
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (Qp p) C]

def frob (K : LimitField p) (w : Place p) : K.toSubgroup := Classical.epsilon fun φ => w.IsFrob K φ.1

end ArtinSoluble.D
