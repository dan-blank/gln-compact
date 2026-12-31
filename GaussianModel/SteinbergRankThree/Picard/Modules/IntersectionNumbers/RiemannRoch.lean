import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Roots
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch02
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.ExactLeaves
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.TwoRootBound.RootRelations
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LineBundleExactness.Main
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.InvertibleBundles.Main
import GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Main
import GaussianModel.SteinbergRankThree.Frames.Degrees.Tame

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter Topology Numbers

open Flat hiding TestSheafData

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  (𝓕 : Family v.variety) (L L' : ℕ → Sys Ω) (q : ℝ) (𝓛 : LeafFamily v) (β : Profile G) (𝒯 : Set (ℕ → Frame Ω G P))

structure Dual : Prop where
  filter : 𝓕.𝒰 = hyperfilter ℕ
  one_le (n) : 1 ≤ 𝓕.unit n
  inverse : 𝓕.Inverse L L'
  undoes {φ} : IsThin S φ → Undoes 𝓕 φ L L'
  dim (a b : ℕ) : 𝓕.dim (L ^ a * L' ^ b) = square q a b

variable {𝓕 L L' q β 𝒯}

end SteinbergRankThree.Picard.Modules
