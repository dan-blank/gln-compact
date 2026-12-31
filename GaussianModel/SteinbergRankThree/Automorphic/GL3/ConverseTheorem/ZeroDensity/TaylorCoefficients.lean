import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.IntervalsDualSums
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroRepulsion.LandauLemma

noncomputable section
namespace AutomorphicGLn.Density
open AutomorphicGLn.Statement AutomorphicGLn.Converse AutomorphicGLn.Converse.Zeros Filter Real Metric ComplexConjugate
open Complex (I)
open scoped Nat

variable {k : Type} [Field k] [NumberField k] {F : Forms k} (P : F.ImaginaryQuadraticCuspFormHypotheses) {δ ε : ℝ}

def coef (σ τ : F.Form) (δ t : ℝ) (l : ℕ) : ℂ :=
  δ ^ (l + 1) * (dir (fun n => naive F σ τ n * (deg n : ℂ) ^ l) (1 + δ + t * I) / l !)

variable [IsImaginaryQuadratic k]

end AutomorphicGLn.Density
