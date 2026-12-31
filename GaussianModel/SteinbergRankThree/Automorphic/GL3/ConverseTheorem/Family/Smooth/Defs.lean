import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def conjLie (a : G k n) (X : Lie n) : Lie n := (infPart a)⁻¹.1 * X * (infPart a).1

end AutomorphicGLn.Family
