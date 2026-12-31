import GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion.VariableExchange
import GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion.LocalOperators

noncomputable section

namespace SteinbergRankThree.Lam.Exchange
open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function Cuts Set
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

local instance : DistribMulAction Gt (Profile 𝔾) := Divisor.instDistribMulActionCarrier (G := 𝔾)

variable (T : DisjointFramings K Bool) (h : Bool → 𝔾) (δ : Bool → Dˣ)

end SteinbergRankThree.Lam.Exchange
