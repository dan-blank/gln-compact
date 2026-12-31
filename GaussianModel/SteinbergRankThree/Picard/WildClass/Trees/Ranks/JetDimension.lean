import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.FundamentalDomain
import GaussianModel.SteinbergRankThree.Lamination.Dimension.Main

noncomputable section

namespace SteinbergRankThree.Lam.Rooted

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function MulOpposite Finset
open Upper (Small small_app eventually_small eq_zero_of_small isFn_pull pull_pull)
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] (F : Rooted ι)
  (L : Label K (ι → Hs) (ι → Γ) (ι → G)) {j : Cocycle σ (ι → Hs) (ι → Γ)} {w t p : ι → ℝ} {ψ : ι → Gt → ℝ} {ε μ : ℝ}

def ker (w : ι → ℝ) (ψ : ι → Gt → ℝ) : L.Sub := ⨅ (δ) (t) (Z) (_ : F.Inside ψ δ t Z), LinearMap.ker (L.only Z * L.app (F.jets w δ t))

end SteinbergRankThree.Lam.Rooted
