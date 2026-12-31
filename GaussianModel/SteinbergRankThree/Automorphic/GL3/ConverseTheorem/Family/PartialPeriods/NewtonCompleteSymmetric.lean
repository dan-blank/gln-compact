import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Defs

noncomputable section
namespace AutomorphicGLn.Family.Orthogonal
open AutomorphicGLn.Statement Finset
export AutomorphicGLn.Converse (Poly)

open MvPolynomial
variable {k : Type} [Field k] (v : Place k)

def powerSum (j : ℕ) : Poly k := if h : 0 < j then X (v, ⟨j, h⟩) else 0

def complete (j : ℕ) : Poly k := if j = 0 then 1 else (j : ℂ)⁻¹ • ∑ i : Fin j, powerSum v (j - i) * complete i
termination_by j

@[simp] theorem powerSum_zero : powerSum v 0 = 0 := by simp [powerSum]

@[simp] theorem complete_zero : complete v 0 = 1 := by rw [complete]; simp

end AutomorphicGLn.Family.Orthogonal
