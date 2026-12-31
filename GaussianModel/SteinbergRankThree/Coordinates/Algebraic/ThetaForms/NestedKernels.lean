import GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Main
import GaussianModel.SteinbergRankThree.Adic.Douglas

namespace SteinbergRankThree.Coordinates.Theta.Forms
open GaussianFoundations Maass RankTwoForms Lam Lin.Sub Submodule

variable {K : Lin} [Tensor K] [ValuedField K] {M N J : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup N] [Module (Bop K)ᵐᵒᵖ N] [Fintype J]
  {W : K.Sub Unit}

noncomputable def into (c : M →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (W : K.Sub Unit) : Submodule (Bop K)ᵐᵒᵖ M := (columnsOf W).comap (.pi fun _ => c)

@[simp] theorem mem_into {c : M →ₗ[(Bop K)ᵐᵒᵖ] Bop K} {t} : t ∈ into c W ↔ (Bop.val (c t)).range ≤ W := by
  change (column _).range ≤ W ↔ _; simp

end SteinbergRankThree.Coordinates.Theta.Forms
