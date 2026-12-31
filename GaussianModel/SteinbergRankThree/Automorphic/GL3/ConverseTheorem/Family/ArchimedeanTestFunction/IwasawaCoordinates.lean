import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.Ground
open AutomorphicGLn.Statement.Adelic ComplexConjugate
open scoped ContDiff

variable {n : ℕ} {g b b' κ κ' : Lie n} {x x' : Fin n → ℝ}

def phase (b : Lie n) : ℂ := ∑ i : Fin n, ∑ j : Fin n with i.1 + 1 = j.1, b i j * (b j j)⁻¹

end AutomorphicGLn.Family.Ground
