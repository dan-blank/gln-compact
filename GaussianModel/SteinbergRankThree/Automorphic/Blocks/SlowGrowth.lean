import GaussianModel.SteinbergRankThree.Automorphic.Blocks.LogarithmIncrements
import GaussianModel.SteinbergRankThree.Automorphic.PrimeMeans

noncomputable section

namespace SteinbergRankThree.Analysis.Blocks

open NumberField Finset Filter Topology Automorphic Real ComplexConjugate

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {m ε : ℝ} {q : Place F → ℕ → ℂ}

variable {A A' : Series S}

@[simp] theorem sums_one (v) : sums A v 1 = A.trace v := by simp [sums, Series.trace]

variable [HasRankin F]

end SteinbergRankThree.Analysis.Blocks
