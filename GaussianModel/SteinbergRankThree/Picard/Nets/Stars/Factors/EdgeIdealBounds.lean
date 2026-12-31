import GaussianModel.SteinbergRankThree.Picard.Nets.Graphs
import GaussianModel.SteinbergRankThree.Lamination.Forests.ContinuousProfiles
import GaussianModel.SteinbergRankThree.Lamination.Ideals.Sections

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations Maass RankTwoForms Half Lam Function Filter Topology Finset
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι J J' κ : Type} [Fintype J] [Fintype J'] [Fintype κ]

namespace Edge

variable (e : Edge ι) {g : ι → G} {z : ι → Hs}

variable [Fintype ι]

variable [DecidableEq ι] (T : DisjointFramings K ι)

variable (e : J → Edge ι) {α : J → Profile 𝔾} {s t : J → ℝ}

variable (α s) in
structure Above : Prop where
  sparse (j) : Sparse graphSpread (support (α j))
  le (j) : ∀ u ∈ (e j).U, s j ≤ α j u
  wide (a) : graphCostWidth * ∑ j, (α j).peak < (T a).w

variable {T e}

end Edge

end SteinbergRankThree.Picard
