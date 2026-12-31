import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FreeMean.FockWickTheorem
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Action
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.Free
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse MvPolynomial Function
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {ψ : AddChar (Adele k) Circle} {F : G k n → ℂ} {Φ : State k n}
  {v w : Place k}

def lam (ν : Fin n → ℤ) (i : Fin n) : ℤ := ν i - (n - 1 - i.1)

variable (P : Finset (Place k)) (ϖ : Place k → (Adele k)ˣ) (t : Fin n → (Adele k)ˣ)

def modulus (ν : Place k → Fin n → ℤ) : ℂ := ∏ w ∈ P, ((√(ResidueFieldSize w) : ℝ) : ℂ) ^ (-∑ i, lam (ν w) i * (2 * i.1 + 1 - n))

variable {P ϖ t} (hϖ : ∀ w ∈ P, IsPrimeIdele w (ϖ w)) (ht : ∀ w ∈ P, ∀ i, Valued.v ((t i).1.2 w) = 1)
include hϖ ht

end AutomorphicGLn.Family.Free
