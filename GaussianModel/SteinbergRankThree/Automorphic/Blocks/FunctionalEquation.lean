import GaussianModel.SteinbergRankThree.Automorphic.Blocks.BlockIntegrals
import GaussianModel.SteinbergRankThree.Automorphic.Blocks.SlowGrowth

noncomputable section

namespace SteinbergRankThree.Analysis.Blocks

open NumberField Finset MeasureTheory Filter Topology Real ComplexConjugate
open Complex (I)

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {w x B m η : ℝ} {f : ℝ → ℝ} {q : Place F → ℕ → ℂ} (A : Series S)

def line (ψ : Hecke F) (t : ℝ) : ℂ := A.L ψ (1 / 2 + t * I)

variable [HasSecond F]

variable [HasRankin F]

def ratio (f : ℝ → ℝ) (Q : ℝ) (q : Place F → ℕ → ℂ) (ψ : Hecke F) (t x : ℝ) : ℂ := smear f x fun ξ => Complex.exp (process Q q ψ t ξ)

end SteinbergRankThree.Analysis.Blocks
