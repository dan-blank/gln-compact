import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles

noncomputable section
namespace AutomorphicGLn.Family.Small
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField Filter MeasureTheory Real
open scoped Pointwise ENNReal

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {X Y : ℝ} {g h : G k r}

def Near (q : ℕ) (δ : ℝ) (a : G k r) : Prop := ∀ i j, IsMul q ((a.1 - 1) i j) ∧ ‖((a.1 - 1) i j).1‖ ≤ δ

variable [IsImaginaryQuadratic k]

end AutomorphicGLn.Family.Small
