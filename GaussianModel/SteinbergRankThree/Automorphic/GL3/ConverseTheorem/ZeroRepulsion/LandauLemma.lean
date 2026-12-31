import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroRepulsion.LogDerivativeSeries

noncomputable section
namespace AutomorphicGLn.Converse.Zeros
open AutomorphicGLn.Statement Filter Topology Real Metric
open Complex (I)

variable {k : Type} [Field k] [NumberField k] {F : Forms k} (P : F.ImaginaryQuadraticCuspFormHypotheses) {σ τ : F.Form}

open Classical in
def pole (σ τ : F.Form) : ℕ := if σ = τ then 1 else 0

@[simp] theorem pole_self (σ : F.Form) : pole σ σ = 1 := by simp [pole]

variable [IsImaginaryQuadratic k]

end AutomorphicGLn.Converse.Zeros
