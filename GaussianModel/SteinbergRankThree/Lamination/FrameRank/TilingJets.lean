import GaussianModel.SteinbergRankThree.Lamination.FrameRank.LowerBounds
import GaussianModel.SteinbergRankThree.Lamination.FrameRank.Tilings
import GaussianModel.SteinbergRankThree.Lamination.Cells.Frame
import GaussianModel.SteinbergRankThree.Surface.Frames.Kernels
import GaussianModel.SteinbergRankThree.Surface.Profile.ThinProfiles

noncomputable section

namespace SteinbergRankThree.Lam.Lists

open GaussianFoundations Maass RankTwoForms Half Function Filter Topology Finset MeasureTheory
open scoped Pointwise

variable [Datum] {σ : Scale} {ι κ : Type} [Fintype ι] [Fintype κ] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Finset Hs}

variable [Complete K]

scoped instance : LocallyFree 𝔾 𝔾 := ⟨.of_forall fun _ _ => mul_eq_right.1⟩

end SteinbergRankThree.Lam.Lists
