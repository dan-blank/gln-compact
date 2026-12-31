import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Cell
import GaussianModel.SteinbergRankThree.Coordinates.Counts.Mass
import GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.Main

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Cuts K AffineLeaf AffineTransversal} {Z Z' : Set G} {z : Hs} {η η' : ℝ}
  {A A' : Addr → ℝ}

instance (L : Cuts K AffineLeaf AffineTransversal) : IsFiniteMeasure (volume.restrict L.window) :=
  isFiniteMeasure_restrict.2 (measure_ne_top_of_subset subset_closure L.bounded.measure_ne_top)

variable {J : Type} {A A' : J → Addr → ℝ} {𝒯 𝒯' : L.Sub} {Y : J → K.Sub Unit}

end SteinbergRankThree.Coordinates.Theta
