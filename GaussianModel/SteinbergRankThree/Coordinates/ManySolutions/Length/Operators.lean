import GaussianModel.SteinbergRankThree.Adic.SupportDisjointness
import GaussianModel.SteinbergRankThree.Adic.Lattice.Sites

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Length
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {α : Type} [Finite α] (Y : α → K.Sub Unit) (c d : α → Bop K) {X : K.Mod Unit} {S : Set Site}
  {θ : Bop K} {u : α → Bop K} {t : ℝ}

def passes : K.Mod Unit := inter fun a => (c a).val.submodulePreimage (sub (Y a) ⊔ ball 0)

def opLen : ℝ := len (ball 0) (passes Y c)

variable [Datum]

end SteinbergRankThree.Coordinates.Many.Length
