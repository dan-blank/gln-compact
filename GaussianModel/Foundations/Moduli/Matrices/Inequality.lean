import GaussianModel.Foundations.Moduli.Matrices.KempfNessBalancing
import GaussianModel.Foundations.Moduli.Matrices.Plane

noncomputable section
namespace GaussianFoundations.Moduli.Matrices
open Module RealInnerProductSpace Finset Filter Topology
variable {α : Type} {N : ℕ}

def dims {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ := finrank K ↥(A ⊓ B)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {w : Fin N → ℝ} {y z : Fin N → Submodule ℝ E}

end GaussianFoundations.Moduli.Matrices
