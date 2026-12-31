import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.ConverseTheorem

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement Filter Real Polynomial

variable {k : Type} [Field k] [NumberField k]

def j₀ (K : ℕ) : ℕ := 2 * (K ^ 2 + 1)

variable (k) in
open Classical in
def bin (K : ℕ) (ex : Finset ℕ) (x : ℝ) : Finset (Power k) :=
  {n ∈ upTo k (x + 1 / (4 * K)) | deg n ∈ Set.Ico x (x + 1 / (4 * K)) ∧ below n.1 ∉ ex ∧ n.2 ≤ j₀ K}

variable (F : Forms k)

end AutomorphicGLn.Converse
