import GaussianModel.MaassForms.Congruence.Functions.Poles
import GaussianModel.MaassForms.Curve.Frames.MovingZeros
noncomputable section
namespace Maass.Congruence
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Factor Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {ι κ : Type} [Finite ι] [Finite κ] {E E' : Divisor G P} {δ δ' η : ℝ} {T : Frame Ω G P} {A B M M' N X : Ω.Sub Unit} {Y : Ω.Sub κ}

theorem excess_image_eq (f : Ω.Map ι κ) (X : Ω.Sub ι) (Y) : exc (f.image X) Y = exc X (f.preimage Y) := by
  rw [excess_eq_rank_sub_rank_inf₂, ← f.image_inf_preimage, f.rk_image, f.rk_image, excess_eq_add_of_le X (f.preimage_mono (bot_le (a := Y))), add_sub_cancel_right]

end Maass.Congruence
