import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses

noncomputable section
namespace AutomorphicGLn.Converse.Zeros
open AutomorphicGLn.Statement Filter Topology Real ComplexConjugate

variable {k : Type} [Field k] [NumberField k] {a : Power k → ℂ} {x : ℝ} {s : ℂ}

def dir (a : Power k → ℂ) (s : ℂ) : ℂ := ∑' n, shift a s n

def mangoldt (a : Power k → ℂ) (n : Power k) : ℂ := (log (ResidueFieldSize n.1) : ℝ) * a n

variable {F : Forms k} {σ τ : F.Form} {θ : ℝ} {β : Place k → Multiset ℂ} {L : ℂ → ℂ}

variable (F) in
def naive (σ τ : F.Form) : Power k → ℂ := mangoldt fun n => F.seq σ n * conj (F.seq τ n)

variable (P : F.ImaginaryQuadraticCuspFormHypotheses) {K : ℕ}

end AutomorphicGLn.Converse.Zeros
