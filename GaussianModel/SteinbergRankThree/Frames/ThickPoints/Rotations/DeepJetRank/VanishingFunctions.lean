import GaussianModel.SteinbergRankThree.Frames.JetShadows.Cell
import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame
import GaussianModel.SteinbergRankThree.Lamination.Forests.ContinuousProfiles

noncomputable section

namespace SteinbergRankThree.Rotations
open GaussianFoundations Maass RankTwoForms Half Lam Cuts Filter Function MulOpposite
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {T : DisjointFramings K (Fin 4)} {g : G} {p : Hs} {ψ : Fin 4 → Profile 𝔾}
  {f : T.label.Fun} {a : Fin 4} {τ : ℝ}

variable (g p) in
@[simps] def tree : Forest (Fin 4) where
  up a := if a = 3 then .inl 0 else .inr (g, p)
  depth := Fin.val
  depth_lt := by grind

end SteinbergRankThree.Rotations
