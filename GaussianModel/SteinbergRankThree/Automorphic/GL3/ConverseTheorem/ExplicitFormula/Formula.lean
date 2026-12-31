import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.Sequences

noncomputable section
namespace AutomorphicGLn
open Complex Statement

def induced {k : Type} [Field k] [NumberField k] (M : Power k → ℂ) (p j : ℕ) : ℂ :=
  ∑ᶠ (n : Power k) (_ : size n = p ^ j), j / (n.2 : ℕ) * M n

end AutomorphicGLn
