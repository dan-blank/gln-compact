import GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Main
import GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Mixtures
import GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Width

noncomputable section
namespace SteinbergRankThree.Hodge.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Variety Finset Hulls
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X Y K : Sys Ω} {α β ζ : V.Cl} {a d s u w δ ε η Λ : ℝ} {p q : Sys Ω × ℝ}

def Level (β : V.Cl) (w : ℝ) (X : Sys Ω) : Prop := ∀ K : Sys Ω, K.IsSub V.const X → β ⬝ V.chern K ≤ K.rank + w * X.rank

end SteinbergRankThree.Hodge.Count
