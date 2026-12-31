import GaussianModel.MaassForms.HardSubspace.Scales.BlockSwaps
import GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Defs

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Lists
open GaussianFoundations Scales Set Filter Letters Real
variable {L : Lin} [Ranked L] {ι κ P : Type} [Finite ι] [Finite κ] [Finite P] {a l m : ℝ} {y : SubspaceFlag₂ L ι} {g : Mat ι ι}

theorem lowers_smul (h : Lowers g y l) (p : 0 < a) (o : a * l ≤ m) : Lowers g (a • y) m := fun t v k => by
  rw [Flag.smul_apply _ p] at k ⊢; exact y.antitone (by field_simp; linarith) (h _ v k)

theorem disp_smul_of_nonneg (y : SubspaceFlag₂ L (P → Bool)) (p : 0 ≤ a) (S) : exchangeDisplacement (a • y) S = a * exchangeDisplacement y S := by
  simp only [exchangeDisplacement, ex, rootMeanSquare_gap, Flag.map_smul, Flag.d2_smul _ _ p, mul_div_assoc]

end Maass.HardSubspace₂.SeparatingFlags₂.Lists
