import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Iwasawa.Global

noncomputable section
namespace AutomorphicGLn.Family.IwasawaMeasure
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Function
open scoped ENNReal NNReal Pointwise

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {T : Set (Option (Place k))} {g : G k n}

def toCorner : G k n →* G k (n + 1) := .mk' (fun g => block rfl g 0 (1 : G k 1)) fun a b => by simp [block_mul]

@[simp] theorem toCorner_castSucc (i j : Fin n) : toCorner g i.castSucc j.castSucc = g i j :=
  block_apply rfl g 0 1 (.inl i) (.inl j)
@[simp] theorem toCorner_column (i : Fin n) : toCorner g i.castSucc (.last n) = 0 := block_apply rfl g 0 1 (.inl i) (.inr 0)
@[simp] theorem toCorner_row (j : Fin n) : toCorner g (.last n) j.castSucc = 0 := block_apply rfl g 0 1 (.inr 0) (.inl j)
@[simp] theorem toCorner_last : toCorner g (.last n) (.last n) = 1 := block_apply rfl g 0 1 (.inr 0) (.inr 0)

variable [IsImaginaryQuadratic k]

variable {p : ℕ} (hp : p.Prime) {ϖ : (Adele k)ˣ} (hϖ : ϖ.1 = 1 + idem {v | under v = p} * ((p : Adele k) - 1))
include hp hϖ

end AutomorphicGLn.Family.IwasawaMeasure
