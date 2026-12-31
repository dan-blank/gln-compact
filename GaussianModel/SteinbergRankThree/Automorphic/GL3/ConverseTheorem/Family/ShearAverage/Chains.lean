import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.Defs
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Matrix
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n r m p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F W W' : G k n → ℂ} {y : ℝ}

namespace Sharp
variable {s : ℕ} {S : Submodule k (Fin n → k)}

def Good {X : Type} (ψ : AddChar (Adele k) Circle) (Y : X → G k n) (γ : G k n) : Prop :=
  ∀ x, ∀ u ∈ Uni k n, γ * Y x = u * γ → generic ψ u = 1

end Sharp

end AutomorphicGLn.Family
