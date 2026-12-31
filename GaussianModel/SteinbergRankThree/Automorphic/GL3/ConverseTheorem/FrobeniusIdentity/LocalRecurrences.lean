import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.FrobeniusIdentity.Expansion
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.FrobeniusIdentity.Translations

noncomputable section
namespace AutomorphicGLn.Converse
open Finset Filter

namespace Frobenius

def trace (g : ℝ → ℂ) (a : Additive TranslationCombination) : ℂ := act a.toMul g 0

variable {K : ℕ} {g : ℝ → ℂ}

end Frobenius
end AutomorphicGLn.Converse
