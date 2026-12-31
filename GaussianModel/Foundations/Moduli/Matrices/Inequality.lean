import GaussianModel.Foundations.Moduli.Matrices.KempfNessBalancing
import GaussianModel.Foundations.Moduli.Matrices.Plane

noncomputable section
namespace GaussianFoundations.Moduli.Matrices
open Module RealInnerProductSpace Finset Filter Topology
variable {α : Type} {N : ℕ}

def dot (r : α → α → ℝ) (w : Fin N → ℝ) (y z : Fin N → α) : ℝ := ∑ k, ∑ l, w k * (w l * r (y k) (z l))

def sqDist (r : α → α → ℝ) (w : Fin N → ℝ) (y z : Fin N → α) : ℝ := dot r w y y - 2 * dot r w y z + dot r w z z

def slack {F : Type} [Field F] [Fintype F] [DecidableEq F] (r : α → α → ℝ) (w : Fin N → ℝ) (y : F × F → Fin N → α)
    (z : Fˣ × F → Fin N → α) (d : F) : ℝ :=
  ∑ j, sqDist r w (y (point 0 j)) (z j.1) - (1 - lam F) / 2 * ∑ j, sqDist r w (y (point d j)) (z j.1)

def dims {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ := finrank K ↥(A ⊓ B)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {w : Fin N → ℝ} {y z : Fin N → Submodule ℝ E}

end GaussianFoundations.Moduli.Matrices
