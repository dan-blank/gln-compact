import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Wick
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.AutomorphyOnAverage.ExponentialSeries
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.Defs

noncomputable section
namespace AutomorphicGLn.Converse.Average
open AutomorphicGLn.Statement MvPolynomial Filter Set Real

variable {k : Type} [Field k] [NumberField k] (ex : Finset ℕ) {E M : Power k → ℂ} {T δ A : ℝ}

def coef (E : Power k → ℂ) (n : Power k) : ℂ := shift E (1 / 2) (conjPower n) / (n.2 : ℕ)

instance : Countable (Place k) := countable_univ_iff.1 <|
  (countable_iUnion fun p => (Weights.Field.finite_below k p).countable).mono fun v _ => by simp

variable [IsImaginaryQuadratic k]

variable {F : Forms k} {N : ℕ} (P : F.ImaginaryQuadraticCuspFormHypotheses) (hM : ∀ n, ‖M n‖ ≤ T) (hδ : δ ∈ Ioo 0 (1 / 2)) (hol : F.HolIn M δ A N)
include P hM hδ hol

end AutomorphicGLn.Converse.Average
