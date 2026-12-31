import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.ProductKoszulComplex
import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.Basic

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations Maass RankTwoForms Half Lam Filter Finset Stars

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem FrameChainWithNet.same (B : FrameChainWithNet K) {v w} (h : 0 ≤ v) (e : w = v + B.w) :
    (Cocycle.pi fun _ : Unit => canonical (σ := σ) w).Same ((Cocycle.pi fun _ => canonical v) * (Line.canon ()).cocycle B.w) := fun _ =>
  (scaledExponent_add h B.pos.le).mono fun i s => by ext; simp [canonical, e, s, mul_add, pow_add, pow_mul]; exact mul_comm ..

end SteinbergRankThree.Picard
