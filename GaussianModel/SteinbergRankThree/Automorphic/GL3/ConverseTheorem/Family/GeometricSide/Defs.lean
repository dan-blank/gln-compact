import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}

def Small (ρ : ℝ) (x : Adele k) : Prop := IsInt x ∧ ‖x.1‖ ≤ ρ

def vec (x : Fin n → k) (g : G k n) : Fin n → Adele k := (fun i => principal k (x i)) ᵥ* g.1

variable (k n) in
def mirabolicQuotMeasure : Measure (G k n) := quot (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n : Subgroup (G k n)) (real k n)

end AutomorphicGLn.Family.GeometricSide₂
