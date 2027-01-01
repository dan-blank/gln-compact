import GaussianModel.Foundations.Moduli.Matrices.KempfNessBalancing
import GaussianModel.Foundations.Moduli.Matrices.Plane

noncomputable section
namespace GaussianFoundations.Moduli.Matrices
open Module RealInnerProductSpace Finset Filter Topology
variable {α : Type} {N : ℕ}

def dims {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ := finrank K ↥(A ⊓ B)

end GaussianFoundations.Moduli.Matrices
