import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses

noncomputable section
namespace AutomorphicGLn.Statement
open NumberField Complex Filter Polynomial

abbrev AllForms := ∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k], Forms k

end AutomorphicGLn.Statement
