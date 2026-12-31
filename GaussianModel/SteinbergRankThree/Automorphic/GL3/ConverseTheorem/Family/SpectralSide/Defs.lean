import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.AdelicHypotheses

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}

variable (k n) in
def iwahori (p₀ q : ℕ) : Set (G k n) := {g | g ∈ PrincipalCongruenceAdelic k n 1 ∧ (∀ i j, j ≤ i → IsMul p₀ ((g.1 - 1) i j)) ∧
  ∀ i j : Fin n, i.1 + 1 = n → IsMul q ((g.1 - 1) i j)}

def affine (ψ : AddChar (Adele k) Circle) (p₀ : ℕ) (g : G k n) : ℂ :=
  generic ψ g * ψ (principal k (p₀ : k)⁻¹ * ∑ i : Fin n with i.1 + 1 = n, ∑ j : Fin n with j.1 = 0, g i j)

end AutomorphicGLn.Family.Spectral
