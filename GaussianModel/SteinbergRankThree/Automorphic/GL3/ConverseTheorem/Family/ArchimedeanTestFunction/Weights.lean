import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.Minors

noncomputable section
namespace AutomorphicGLn.Family.Ground
open Matrix

variable {n : ℕ} {μ μ' l : Fin n → ℕ}

def mono (l : Fin n → ℕ) (t : Fin n → ℂ) : ℂ := ∏ i, t i ^ l i

end AutomorphicGLn.Family.Ground
