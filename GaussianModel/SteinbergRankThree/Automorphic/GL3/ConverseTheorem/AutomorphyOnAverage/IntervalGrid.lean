import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.Defs

noncomputable section
namespace AutomorphicGLn.Converse.Average
open AutomorphicGLn.Statement Filter Set Real

def left (K : ℕ) (ξ : ℝ) : ℝ := ⌊ξ * (4 * K)⌋ / (4 * K)

variable (K : ℕ) [NeZero K]

variable {k : Type} [Field k] [NumberField k] (ex : Finset ℕ)

end AutomorphicGLn.Converse.Average
