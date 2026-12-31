import GaussianModel.SteinbergRankThree.Automorphic.Blocks.LogarithmIncrements
import GaussianModel.SteinbergRankThree.Automorphic.SecondMoment.Defs

noncomputable section

namespace SteinbergRankThree.Analysis.Blocks

open NumberField Finset MeasureTheory Filter Topology Automorphic
open Complex (I exp)
open scoped FourierTransform Real ContDiff

variable {w x x' K C η : ℝ} {f : ℝ → ℝ} {g D D' : ℝ → ℂ}

def smear (f : ℝ → ℝ) (x : ℝ) (g : ℝ → ℂ) : ℂ := ∫ ξ, f ξ * (expMulI₂ (ξ * x) * g ξ)

namespace Window

variable (W : Window w f)
include W

theorem compact : HasCompactSupport (hat f) := .intro (isCompact_closedBall 0 (4 * w)) fun x n => W.zero x (le_of_lt (by simpa using n))

end Window

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {Q : ℝ} {𝔫 : Ideal (𝓞 F)}

namespace Window

variable (W : Window w f) (o : 1 < Q)
include W o

end SteinbergRankThree.Analysis.Blocks.Window
