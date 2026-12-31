import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.LatticeShortVectors
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Cores
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {ℓ : ℕ → ℝ} {ρ ρ' : ℝ} {g : G k n} {S S' : Submodule ℚ (Fin n → ℚ)} {x : Fin n → ℚ}

@[fun_prop] theorem continuous_vec (x : Fin n → k) : Continuous fun g : G k n => vec x g :=
  continuous_const.matrix_vecMul Units.continuous_val

section
variable (e : r + s = n) {R : Type} [Semiring R]

variable (R) in
def pad : (Fin r → R) →ₗ[R] Fin n → R where
  toFun x i := Sum.elim x 0 ((split e).symm i)
  map_add' x y := by ext i; simp only [Pi.add_apply]; cases (split e).symm i <;> simp
  map_smul' c x := by ext i; simp only [Pi.smul_apply]; cases (split e).symm i <;> simp

@[simp] theorem pad_inl (x : Fin r → R) (i) : pad e R x (split e (.inl i)) = x i := by simp [pad]
@[simp] theorem pad_inr (x : Fin r → R) (i) : pad e R x (split e (.inr i)) = 0 := by simp [pad]

variable (h : G k r) (X : Matrix (Fin s) (Fin r) (Adele k)) (g : G k s)

end

end AutomorphicGLn.Family.GeometricSide₂.Cores
