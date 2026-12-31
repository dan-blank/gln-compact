import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.Defs
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Shear
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {ρ σ : ℝ} {x y : Adele k}

def up {I J : Type} (M : Matrix I J k) : Matrix I J (Adele k) := M.map (principal k)

@[simp] theorem up_apply {I J : Type} (M : Matrix I J k) (i j) : up M i j = principal k (M i j) := rfl

@[simp] theorem up_one : up (1 : Matrix (Fin n) (Fin n) k) = 1 := by simp [up]

@[simp] theorem up_zero {I J : Type} : up (0 : Matrix I J k) = 0 := by simp [up]

variable [IsImaginaryQuadratic k]

end AutomorphicGLn.Family.GeometricSide₂.Shear
