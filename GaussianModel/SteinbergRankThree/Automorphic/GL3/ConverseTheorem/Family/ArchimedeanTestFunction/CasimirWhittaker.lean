import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.RootOperators
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.IwasawaCoordinates
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.AdelicHypotheses
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth

noncomputable section
namespace AutomorphicGLn.Family.Ground
open AutomorphicGLn.Statement.Adelic
open Complex (I)
open Matrix (single unitaryGroup)
open scoped ContDiff

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {c : ℝ} {f : G k n → ℂ} {g : G k n} {b κ u : Mat n} {x : Fin n → ℝ}
  {a : (Fin n → ℝ) → ℂ} {p : Pol n} {i j : Fin n}

def mat (g : G k n) : Mat n := (infPart g).1

@[simp] theorem mat_atInfinity (a : GL (Fin n) ℂ) : mat (atInfinity a : G k n) = a.1 := by simp [mat]

end AutomorphicGLn.Family.Ground
