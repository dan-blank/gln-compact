import GaussianModel.SteinbergRankThree.Adic.Douglas
import GaussianModel.SteinbergRankThree.Adic.Lattice.Sites

noncomputable section

namespace SteinbergRankThree.Bop
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {a b e u v : Bop K} {θ θ' t : ℝ} {S : Set Site}

protected def len (a : Bop K) (θ : ℝ) : ℝ := len a.lattice (ball θ)

protected theorem len_nonneg (a : Bop K) (θ) : 0 ≤ a.len θ := len_nonneg ..

variable [Datum]

end SteinbergRankThree.Bop
