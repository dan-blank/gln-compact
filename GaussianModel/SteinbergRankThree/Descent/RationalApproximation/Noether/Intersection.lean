import GaussianModel.RankTwo.TameSystems.GeneralSubspaces.FrameIndependence
import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.FullSystems.Basic
import GaussianModel.RankTwo.TameSystems.Quotient.TaylorFormula
import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Noether.Ingleton

namespace SteinbergRankThree.Descent.Noether
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Varieties.Stable Maass.Hulls Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {S₀ S₁ S₂ W X Y O : ∀ n, Sys (Ω n)} {Λ Λ' D : ℝ} {κ : I → ℝ}

theorem Alike.symm (a : Alike 𝓕 X W) : Alike 𝓕 W X := ⟨a.right, a.left, by simpa using a.share.inv₀⟩

theorem Alike.trans (a : Alike 𝓕 X Y) (b : Alike 𝓕 Y W) : Alike 𝓕 X W :=
  ⟨a.left, b.right, (mul_one (1 : ℝ) ▸ a.share.mul b.share).congr' (a.right.mono fun _ y => div_mul_div_cancel₀ y.pos.ne')⟩

variable [∀ n, Complete (Ω n)]

end SteinbergRankThree.Descent.Noether
